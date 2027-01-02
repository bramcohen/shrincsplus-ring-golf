"""Independent replay of astra-w21's adaptive-bank exact kernel option (2752/2754).

Verifies operand bounds (mantissa m <= 1024 shift d, Bank.read a < 4096 shift e),
22-bit scalar products m * a < 2^22, exact arbitrary-shift dot-product evaluation
sum_c ((m_c * a_c) << (d_c + e_c)) * unit == sum_c v_c * val_c, deck-first vs
packet-first associativity, intra-dot shift spreads, and per-cell tick margins
for both adaptive-bank routes (Route 2A fine-bank adaptive 10@14, 9@15..17, 8@else;
Route 2B grouped-middle adaptive 10@14..15, 9@16..17, 8@else).

Default mode checks 100% of LateDirectTables (152,175 21-bit entries) and
LateDirectLevelData (50,508 23-bit entries) plus critical loads n in {7,8,14,15,16,17}
(covering p in {8,9,10}, global tightest margin +5 at u=64, n=7, and the full
n=14..17 adaptive window) in <15s for replay_notes.py. Pass --all to replay all
66 (u, n) pairs (n=7..28) across both routes.
"""

from functools import cache
from math import ceil, comb
from pathlib import Path
import re
import sys
from types import SimpleNamespace
from unittest.mock import patch

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
sys.path.insert(0, str(SCRIPT_DIR))

import Uniform2754WorkerThreeLateInvoices as I
import Uniform2754WorkerThreeLateSat as S
import late_direct_six as six
from late_direct_rate_layout import key_of, tri


def read_src(name: str) -> str:
    return (REPO_ROOT / "src" / f"{name}.lean").read_text()


def hex_literals(text: str) -> list[int]:
    return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", text)]


def field(words: list[int], bits: int, i: int) -> int:
    return (words[i >> 8] >> (bits * (i & 255))) & ((1 << bits) - 1)


def decode_ae(x: int) -> tuple[int, int, int]:
    """Decode 21-bit LateDirectBank word into (a < 4096, shift e, value = a << e)."""
    assert 0 <= x < (1 << 21)
    q = x >> 11
    if q < 2:
        a, e = x, 0
    else:
        a, e = 2048 + (x & 2047), q - 1
    assert 0 <= a < 4096 and 0 <= e <= 1022
    val = x if q < 2 else ((2048 + (x & 2047)) << (q - 1))
    assert (a << e) == val
    # LateDirectInvoiceRead.charge special case (f=9, k+d>=9) multiplies by 2:
    assert (2 * val) == (a << (e + 1))
    return a, e, val


def audit_tables_and_levels():
    fine_txt, pool_txt = read_src("LateDirectTables").split("def poolTable")
    tables_raw = [tuple(map(hex_literals, text.split("body j :="))) for text in (fine_txt, pool_txt)]

    ends = []
    max_as = []
    max_es = []
    for heads, body in tables_raw:
        max_end = 0
        for idx in range(len(heads) * 256):
            h = field(heads, 28, idx)
            cnt = h & 31
            off = h >> 10
            if cnt and off + cnt > max_end:
                max_end = off + cnt
        max_a = 0
        max_e = 0
        for j in range(max_end):
            a, e, v = decode_ae(field(body, 21, j))
            assert v > 0
            if a > max_a:
                max_a = a
            if e > max_e:
                max_e = e
        ends.append(max_end)
        max_as.append(max_a)
        max_es.append(max_e)

    offsets, values = map(hex_literals, read_src("LateDirectLevelData").split("values j :="))
    lvl_cells = 0
    max_sig = 0
    gt_1024 = 0
    sat_cnt = 0
    for p in range(32, 44):
        for d in range(18):
            base = field(offsets, 15, 18 * (p - 32) + d)
            for s in range(29 - d):
                for a in range(s + 1):
                    x = field(values, 23, base + tri(s) + a)
                    lvl_cells += 1
                    q = x >> 15
                    sig = x if q < 2 else (32768 + (x & 32767))
                    exp = 0 if q < 2 else (q - 1)
                    assert 0 <= sig < 65536
                    if sig > max_sig:
                        max_sig = sig
                    if sig > 1024:
                        gt_1024 += 1
                    if (sig << exp) >= (1 << 224) - 1:
                        sat_cnt += 1

    @cache
    def level_fn(b: int, d: int, a: int, r: int) -> int:
        base = field(offsets, 15, 18 * (b - 32) + d)
        x = field(values, 23, base + tri(a + r) + a)
        q = x >> 15
        return min((1 << 224) - 1, x if q < 2 else (32768 + (x & 32767)) << (q - 1))

    return tables_raw, level_fn, (
        ends[0], ends[1], max(max_as), max_es[0], max_es[1],
        lvl_cells, max_sig, gt_1024, sat_cnt,
    )


def build_ae_banks(tables_raw):
    class RowsAE:
        def __init__(self, family: int, pooled: bool):
            self.family = family
            self.pooled = pooled

        @cache
        def get_ae(self, key):
            f = self.family
            heads, body = tables_raw[self.pooled]
            result = []
            for o in range(2):
                for tag in ([0, 2] if not self.pooled and f < 6 else [0]):
                    idx = key_of(f, self.pooled, key, o, tag)
                    h = field(heads, 28, idx)
                    start = (h >> 5) & 31
                    for offset in range(h & 31):
                        a, e, v = decode_ae(field(body, 21, (h >> 10) + offset))
                        if v:
                            s = start + offset
                            assert s <= sum(key[1:])
                            if self.pooled or f >= 6:
                                result.append((o, s, a, e, v))
                            else:
                                result.append((o, s, tag, a, e, v))
            return tuple(result)

        @cache
        def get(self, key, default):
            rows = self.get_ae(key)
            if not rows:
                return default
            if self.pooled or self.family >= 6:
                return [(o, s, v) for o, s, a, e, v in rows]
            return [(o, s, tag, v) for o, s, tag, a, e, v in rows]

    return {
        f: SimpleNamespace(
            family=f,
            radix=255 if f < 4 else 1445 if f == 4 else six.replay.R.R,
            fine=RowsAE(f, False),
            pool=RowsAE(f, True),
        )
        for f in range(10)
    }


class KernelStats:
    def __init__(self):
        self.dot_calls = 0
        self.mul_terms = 0
        self.max_m = 0
        self.max_d = 0
        self.max_a = 0
        self.max_e = 0
        self.max_ma = 0
        self.max_len = 0
        self.max_spread_de = 0
        self.spread_gt_42 = 0
        self.deck_first_checks = 0

    def check_dot(self, terms_md_ae, unit: int, expected_val: int) -> int:
        self.dot_calls += 1
        n_t = len(terms_md_ae)
        if n_t > self.max_len:
            self.max_len = n_t
        self.mul_terms += n_t
        acc = 0
        min_de = 10**9
        max_de = -1
        for m, d, a, e in terms_md_ae:
            assert 1 <= m <= 1024
            assert 1 <= a < 4096
            assert d >= 0 and e >= 0
            ma = m * a
            assert ma < (1 << 22)
            sh = d + e
            acc += ma << sh
            if m > self.max_m:
                self.max_m = m
            if d > self.max_d:
                self.max_d = d
            if a > self.max_a:
                self.max_a = a
            if e > self.max_e:
                self.max_e = e
            if ma > self.max_ma:
                self.max_ma = ma
            if sh < min_de:
                min_de = sh
            if sh > max_de:
                max_de = sh
        assert acc * unit == expected_val
        if n_t >= 2:
            sde = max_de - min_de
            if sde > self.max_spread_de:
                self.max_spread_de = sde
            if sde > 42:
                self.spread_gt_42 += 1
        return acc * unit


def replay_loads(deck, loads, prec_fn, pub_ticks, weights, hybrid: bool):
    stats = KernelStats()
    ticks_out = {}
    margins_out = {}

    for n in loads:
        p_bits = prec_fn(n)
        assert p_bits in (8, 9, 10)
        unit = 1 << (38 * n - 151)

        def make_page(u: int, b: int, following):
            rates = deck[S.index(u, b)]
            old, D = S.grid(u, b)
            word = 16 * rates.radix
            scale = (D ** n) * 4 * (word ** (n + 1))
            if b >= 8:
                terminal, large = I.book(n, b, deck)

            def pay(invoice: int, raw: int):
                unrounded = ((invoice + (raw + scale - 1) // scale + 12 + unit - 1) // unit) * unit
                x, rem = divmod(unrounded, unit)
                assert x > 0 and rem == 0
                d = max(0, (x - 1).bit_length() - p_bits)
                m = ((x - 1) >> d) + 1
                assert 1 <= m <= (1 << p_bits) <= 1024
                assert d == 0 or m > (1 << (p_bits - 1))
                return m, d, (m << d) * unit

            @cache
            def factor(k: int, d_deg: int) -> int:
                return (D ** (n - d_deg)) * (word ** (n - k - d_deg))

            @cache
            def high(i: int, k: int):
                if b in (0, 10):
                    return 0, 0
                ws = I.pooled(D // 2048, old, n - k, n - k)
                total = tail = 0
                for d_deg, w in enumerate(ws):
                    rows_ae = rates.pool.get_ae((i, k, d_deg))
                    exact_sum = 0
                    terms_md_ae = []
                    for o, s, a, e, v in rows_ae:
                        m_q, d_q, val_q = following[1](o, s)
                        exact_sum += v * val_q
                        terms_md_ae.append((m_q, d_q, a, e))
                    stats.check_dot(terms_md_ae, unit, exact_sum)
                    piece = w * factor(k, d_deg) * exact_sum
                    total += piece
                    if k + d_deg > 10:
                        tail += piece
                return total, tail

            @cache
            def pool_md(i: int, k: int):
                return pay(large(i, k) if b >= 8 else 0, high(i, k)[0])

            @cache
            def dot_fine(i: int, k: int, d_deg: int, e_deg: int, depth: int, y: int, z: int, tag: int):
                ak = k + d_deg
                rows_ae = rates.fine.get_ae((i, k, e_deg, d_deg - e_deg))
                exact_sum = 0
                terms_md_ae = []
                for row in rows_ae:
                    if rates.family >= 6:
                        o, s, a, e, v = row
                        t = 0
                    else:
                        o, s, t, a, e, v = row
                    if s > 10:
                        m_q, d_q, val_q = following[1](o, s)
                    else:
                        m_q, d_q, val_q = following[0](o, depth, s, ak - s, y, z, t + tag)
                    exact_sum += v * val_q
                    terms_md_ae.append((m_q, d_q, a, e))
                return stats.check_dot(terms_md_ae, unit, exact_sum), terms_md_ae

            if not (hybrid and b not in (0, 10)):
                @cache
                def rows_poly(k: int, x: int, y: int, z: int, t: int, age: int):
                    pairs = I.bands(D // 2048, old, n - k - x, age, y, z, t)
                    return I.triangle(pairs, 10 - k if b else 0)

                @cache
                def fine_md(i: int, age: int, k: int, x: int, y: int, z: int, t: int):
                    inv = terminal(i, age, k, x, y, z, t) if b >= 8 else 0
                    if b == 10:
                        return pay(inv, 0)
                    raw = high(i, k)[1]
                    for d_deg, row in enumerate(rows_poly(k, x, y, z, t - t % 3, age)):
                        nxt = S.carry(n, b, age, x, y, z, t, k + d_deg)
                        acc_df = 0
                        acc_pf = 0
                        check_assoc = (n in (7, 14) and b == 1 and age == 3 and x == 0)
                        for e_deg, w in enumerate(row):
                            if w:
                                dval, terms = dot_fine(i, k, d_deg, e_deg, *nxt)
                                acc_df += w * dval
                                if check_assoc:
                                    for m_q, d_q, a_c, e_c in terms:
                                        acc_pf += (w * ((m_q * a_c) << (d_q + e_c))) * unit
                        if check_assoc:
                            assert acc_df == acc_pf
                            stats.deck_first_checks += 1
                        raw += factor(k, d_deg) * acc_df
                    return pay(inv, raw)

                return fine_md, pool_md

            @cache
            def middle_dot(i: int, k: int, d_deg: int, r_cnt: int):
                j = k + d_deg
                rows_ae = rates.pool.get_ae((i, k, d_deg))
                exact_sum = 0
                terms_md_ae = []
                for o, s, a, e, v in rows_ae:
                    m_q, d_q, val_q = following[0](o, 1, s, j - s, 0, r_cnt, 2 if j > s else 0)
                    exact_sum += v * val_q
                    terms_md_ae.append((m_q, d_q, a, e))
                return stats.check_dot(terms_md_ae, unit, exact_sum)

            @cache
            def weights_h(k: int, x: int, y: int, z: int, tag: int, age: int):
                pairs = I.bands(D // 2048, old, n - k - x, age, y, z, tag)
                return (I.triangle(pairs, 5 - k) if k <= 5 else []), six.diagonal(pairs)

            @cache
            def fine_md_h(i: int, age: int, k: int, x: int, y: int, z: int, tag: int):
                tri_rows, cap_ws = weights_h(k, x, y, z, tag - tag % 3, age)
                raw = high(i, k)[1]
                for d_deg, row in enumerate(tri_rows):
                    nxt = S.carry(n, b, age, x, y, z, tag, k + d_deg)
                    raw += factor(k, d_deg) * sum(
                        w * dot_fine(i, k, d_deg, e_deg, *nxt)[0] for e_deg, w in enumerate(row) if w
                    )
                for d_deg in range(max(0, 6 - k), min(len(cap_ws), 11 - k)):
                    a_n, yy, r_cnt, t_n = S.carry(n, b, age, x, y, z, tag, k + d_deg)
                    assert (a_n, yy, t_n) == (1, 0, 0)
                    raw += cap_ws[d_deg] * factor(k, d_deg) * middle_dot(i, k, d_deg, r_cnt)
                return pay(terminal(i, age, k, x, y, z, tag) if b >= 8 else 0, raw)

            return fine_md_h, pool_md

        suffix = None
        for b in range(10, 1, -1):
            suffix = make_page(16, b, suffix)
        margins = []
        for k_idx, u in enumerate((16, 32, 64)):
            root_fine = make_page(u, 0, make_page(u, 1, suffix))[0]
            amt = sum(comb(n, k) * ((u - 1) ** (n - k)) * root_fine(0, 3, k, 0, 0, 0, 0)[2] for k in range(n + 1))
            den = (u ** n) * (4096 ** n) * 4 * (six.replay.R.T.WORD ** (n + 1)) * (2 ** 72) * (2048 ** n)
            tk = ceil(weights[u, n] * amt / den)
            ticks_out[k_idx, n] = tk
            margins.append(pub_ticks[k_idx][n - 1] - tk)
        margins_out[n] = tuple(margins)

    return ticks_out, margins_out, stats


def main():
    full_all = "--all" in sys.argv[1:]
    tables_raw, level_fn, tbl_summary = audit_tables_and_levels()
    (
        fine_words, pool_words, max_a_tbl, max_e_fine, max_e_pool,
        lvl_cells, max_lvl_sig, lvl_gt_1024, lvl_sat,
    ) = tbl_summary
    assert (fine_words, pool_words, max_a_tbl, max_e_fine, max_e_pool) == (37897, 114278, 4095, 337, 541)
    assert (lvl_cells, max_lvl_sig, lvl_gt_1024, lvl_sat) == (50508, 65532, 44635, 0)

    deck = build_ae_banks(tables_raw)
    fees_src = read_src("LateDirectSixFees").split("def ticks")[1]
    pub_ticks = [list(map(int, row.split(","))) for row in re.findall(r"\| [012] => \[([^\]]+)\]", fees_src)]

    loads = tuple(range(7, 29)) if full_all else (7, 8, 14, 15, 16, 17)
    weights = six.replay.E.weights(tuple((k, n) for k in range(3) for n in loads))

    with patch.object(I.V.T, "level", level_fn), patch.object(I, "prices", six.common.prices), patch.object(
        six.common, "mass", six.bound
    ):
        ticks_A, margins_A, stA = replay_loads(
            deck, loads, lambda n: 10 if n == 14 else (9 if 15 <= n <= 17 else 8), pub_ticks, weights, hybrid=False
        )
        ticks_B, margins_B, stB = replay_loads(
            deck, loads, lambda n: 10 if 14 <= n <= 15 else (9 if 16 <= n <= 17 else 8), pub_ticks, weights, hybrid=True
        )

    assert margins_A[7] == (12344, 697, 5) and margins_B[7] == (12344, 697, 5)
    assert margins_A[14] == (464638, 29854, 220) and margins_A[15] == (594720, 29762, 229)
    assert margins_B[14] == (309640, 13025, 69) and margins_B[15] == (674834, 36052, 209)
    assert margins_B[16] == (883306, 43168, 133) and margins_B[17] == (1483288, 90372, 441)
    assert min(min(m) for m in margins_A.values()) == 5
    assert min(min(m) for m in margins_B.values()) == 5
    assert stA.max_m == 1024 and stB.max_m == 1024
    assert stA.max_a < 4096 and stB.max_a < 4096
    assert stA.max_ma < (1 << 22) and stB.max_ma < (1 << 22)
    assert stA.deck_first_checks > 0

    if full_all:
        low_1_6 = sum(pub_ticks[k][n - 1] for k in range(3) for n in range(1, 7))
        assert low_1_6 + sum(ticks_A.values()) == 685_405_813
        assert low_1_6 + sum(ticks_B.values()) == 690_519_385

    print(
        f"tables fine={fine_words} pool={pool_words} max_a={max_a_tbl} "
        f"max_e={max_e_fine}/{max_e_pool} level_cells={lvl_cells} "
        f"max_sig={max_lvl_sig} gt1024={lvl_gt_1024} sat={lvl_sat}"
    )
    print(
        f"replay loads={len(loads)} dotsA={stA.dot_calls} dotsB={stB.dot_calls} "
        f"max_m={stA.max_m} max_ma={stA.max_ma} spread_de={stA.max_spread_de}/{stB.max_spread_de} "
        f"min_margin={min(min(m) for m in margins_A.values())}/{min(min(m) for m in margins_B.values())}"
    )


if __name__ == "__main__":
    main()
