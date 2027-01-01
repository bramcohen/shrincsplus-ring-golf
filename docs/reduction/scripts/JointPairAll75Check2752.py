"""Verify all 75 corrected-kernel (bookOf b = 8 for b >= 8) PairBound inequalities for L.3.4.1.

Replays Lean's computable `fastJointKernel` across all 75 priced (k, q) pairs (3,825 groups,
9,704 cases in `cases selected k q`) using:
- `bookOf b = if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8` (radix 2025, lookup last at b >= 8),
- `StrictTerminal.fastTerminalVec` (exact 13x5 `strictTab` strict OR-growth guard table),
- `upperRef` (exact per-rate first-block sieve table on `Wave.Books.capsOf q`),
- `Core.masks`, `Core.core` (`t.2.2 < 2^431`), `Core.tail` (`tailExact = true`), and `Matrix.matrix`,
asserting on EVERY case that `Core.masks != none`, `Core.core != none`, `Core.tailExact == true`,
`0 <= site <= 65536`, and `(Dated.inputs k q c (fastJointData k q c prev)).roundedValue == some v`
(zero `.getD 0` fallbacks), then checks all 75 natural-number inequalities:
  a * pairY fastJointKernel k q <= cs75 k q * (b * ((16 * 2^k)^q * 2^200)).
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import ceil, gcd
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))

import Uniform2752InteriorBandTicks as ticks_mod
import Uniform2754WorkerThreeInteriorFold as F

STRICT_TAB = [
    [0, 0, 37114784, 3750766465288, 7654658310587736],
    [2320, 127136708, 818112301176, 1106886320492880, 0],
    [78740632, 329921788500, 419139834986616, 169829918060528976, 0],
    [215389451032, 327825869830604, 201188506845130680, 30378770757372290160, 0],
    [341024534783368, 290211397139963748, 96643167422847953208, 5913427265849148139536, 0],
    [450011273489368600, 248253913629430451468, 46997849988107012025336, 1217417430688929298544880, 0],
    [544196622107750743912, 210025606408234890113220, 23153839181010673667959416, 261068162402325801748232976, 0],
    [626191398489479041131832, 177537170958688435165283564, 11535600779716380850603103160, 57771006595135976420560976880, 0],
    [698400424565142426396796168, 150758287954658506571455916388, 5800193327000639221660892682168, 13109234977548439422975376259856, 0],
    [762856744689881210030573849560, 128970844728188861211904559690828, 2938087492577513596772526685314936, 3036767431662066199706072731300080, 0],
    [821215111569026505869654083431592, 111304594440208349508320199665409540, 1497276842446202908595577612155412216, 715751103701396304681866293583548176, 0],
    [874793755796611865336585634836000632, 96947252774116051725747664723238359724, 766815270154707106667240762645925962040, 171201610111121953574897633191261820400, 0],
    [924630745386935405721846368513597898568, 85212722499271237623171995298208563038628, 394346358025231770801956945170637235484728, 41472375251529122726752115614687581704976, 0],
]

CS75 = [
    [2967, 51058, 551535, 3212286, 3897056, 5064699, 7022851, 11768961, 18612618, 28594227, 43254278, 60186537, 84648084, 105792250, 125578544, 145946976, 160592153, 169350537, 164986658, 119561937, 109612373, 87253211, 68062300, 59420111, 49507255],
    [125, 2402, 28989, 246342, 1444635, 3047211, 2919533, 2816488, 5031196, 7917636, 10388030, 14482458, 20427540, 24797455, 31502097, 38805614, 45735612, 53248078, 57546385, 46661788, 47611078, 42314120, 36457016, 35299189, 31753215],
    [2, 22, 258, 2170, 12729, 64359, 269060, 965926, 2612666, 3603951, 1872417, 798011, 521547, 790235, 826465, 1218044, 1532298, 1807124, 2052805, 1765689, 2010571, 1501595, 1276600, 1307753, 940252],
]

GUARD_MULTS = [
    (1020 ** 4) * 24 * (2048 ** 4),
    (1020 ** 3) * 24 * (2048 ** 3),
    (1020 ** 2) * 12 * (2048 ** 2),
    1020 * 4 * 2048,
    1,
]


@cache
def fast_terminal_vec(rate: int) -> tuple[tuple[int, int], ...]:
    g = max(1, rate)
    digits = []
    for h in range(5):
        best = 0
        cs = [h] if h < 4 else list(range(4, 13))
        for c in cs:
            row = STRICT_TAB[c]
            num = sum(row[i] * (g ** i) * GUARD_MULTS[i] for i in range(5)) << 200
            den = (1020 ** (c + 5)) * 24 * (2048 ** 4) * (16 ** max(0, c - 4))
            val = (num + den - 1) // den
            if val > best:
                best = val
        digits.append((best, 0))
    return tuple(digits)


def eval_lean_band_book8(u: int, q: int, j: int, triple: bool, e: int, previous: int, prices) -> tuple[int, int]:
    k_idx = (16, 32, 64).index(u)
    first = max(0, 6 - k_idx - j)
    last = 2 if triple else 6
    g0 = prices.guard[0] if len(prices.guard) > 0 else 1
    g1 = prices.guard[1] if len(prices.guard) > 1 else 1
    V = {0: fast_terminal_vec(g0), 4: fast_terminal_vec(g1)}
    Z = {}
    max_site = 0
    for b in reversed(range(11)):
        # Python enum 3 = (2025, last) matches Lean corrected bookOf b = 8 for b >= 8
        book = 0 if b == 0 else 1 if b == 1 else 2 if b < 8 else 3
        i = 4 * b
        hi = F.J.cap(u, b, e)
        lo = F.J.cap(u, b, previous) if previous else 0
        flags = range(1 << min(3, b)) if b <= 9 else (0, 2, 4, 6)
        rel = min(4, max(-1, j - i))
        local = tuple((l, i + l - j) for l in range(4) if j < i + l <= j + last)
        Y = {}
        next_changes = {}
        for f in flags:
            sites = prices.arrivals[f >> 1][i : i + 4]
            ms = max(sites)
            if ms > max_site:
                max_site = ms
            assert 0 <= min(sites) and ms <= 65536
            charges = tuple(x[f] for x in prices.slots[i : i + 4])

            def mk_block(force=-1, free=0):
                return F.matrix(book, sites, hi, lo, charges, rel, b >= 9, force=force, free=free)

            plain = mk_block()
            a = F.advance(plain, V, f)
            extra = {d: F.advance(plain, v, f) for d, v in Z.items()}
            for l, d in local:
                assert d not in extra
                extra[d] = F.advance(mk_block(free=1 << l), V, f)
                if sites[l]:
                    assert (d + 6) not in extra
                    extra[d + 6] = F.advance(mk_block(force=l), V, f)
            if b == j // 4:
                before_b = 28 if b == 0 else (18 if b == 1 else 12)
                centers_b = 29 if b == 0 else (7 if b == 1 else 4)
                terms = F.first_terms(
                    q, first, triple, prices.front[f], hi, centers_b, before_b, F.J.mix
                )
                extra[0] = a
                row = []
                for c_idx, mix in enumerate(terms):
                    total = over = 0
                    for d, v in extra.items():
                        full, new = v[c_idx]
                        w_d = mix[d] if d < len(mix) else 0
                        total += full * w_d
                        over += new * w_d
                    row.append((total, over))
                Y[f] = F.rounded(row, F.DEN * F.W.FRONT)
            else:
                Y[f] = F.rounded(a)
                for d, v in extra.items():
                    next_changes.setdefault(d, {})[f] = F.rounded(v)
        V, Z = Y, next_changes
    assert not Z, "roundedValue == none"
    initial = F.W.initial(u, q)[:29]
    return sum(a * b for a, (_, b) in zip(initial, V[0], strict=True)), max_site


def eval_load_desc(q: int):
    assert F.J.S.sieve is ticks_mod.grid.original
    plan = ticks_mod.load(ROOT / "src/Uniform2752InteriorBandPlan.lean")
    out = []
    max_site = 0
    for (u, q_p, j, branch), digit in plan:
        if q_p != q:
            continue
        k = (16, 32, 64).index(u)
        triple = bool(branch)
        prev = 0
        for e in ticks_mod.frozen.caps(q, digit):
            prices = F.P.rates(u, q, e, j, triple, cover_price=F.price)
            y8, ms = eval_lean_band_book8(u, q, j, triple, e, prev, prices)
            if ms > max_site:
                max_site = ms
            out.append((k, q, y8))
            prev = e
    return max_site, out


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    weights_lean = {}
    for q in range(4, 29):
        txt = (ROOT / f"src/Uniform2752InteriorBandTicks_q{q}.lean").read_text(encoding="utf-8")
        for m in re.finditer(
            r"theorem weight_(\d)_(\d+) : W \d \d+ = \((0x[0-9a-f]+) : ℚ\) / (0x[0-9a-f]+)",
            txt,
        ):
            k_i, q_i = int(m[1]), int(m[2])
            a_val, b_val = int(m[3], 16), int(m[4], 16)
            assert gcd(a_val, b_val) == 1 and b_val > 0
            assert Fraction(a_val, b_val) == F.J.weights()[16 << k_i, q_i]
            weights_lean[k_i, q_i] = (a_val, b_val)
    assert len(weights_lean) == 75

    workers = min(18, os.cpu_count() or 4)
    pair_y = {(k, q): 0 for k in range(3) for q in range(4, 29)}
    total_cases = 0
    global_max_site = 0
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for ms, recs in pool.map(eval_load_desc, range(28, 3, -1)):
            if ms > global_max_site:
                global_max_site = ms
            total_cases += len(recs)
            for k, q, y8 in recs:
                pair_y[k, q] += y8
    assert total_cases == 9704
    assert global_max_site == 3681

    exact_sum = Fraction(0)
    sum_ceil = 0
    sum_cs75 = 0
    digest = sha256()
    for k in range(3):
        u = 16 << k
        for q in range(4, 29):
            a, b = weights_lean[k, q]
            y8 = pair_y[k, q]
            cs = CS75[k][q - 4]
            den_shift = (u ** q) * (1 << 200)
            assert a * y8 <= cs * (b * den_shift), (k, q, y8, cs)
            ep = Fraction(a * y8, b * den_shift)
            exact_sum += ep
            c_ticks = ceil(ep)
            sum_ceil += c_ticks
            sum_cs75 += cs
            digest.update(f"{k} {q} {y8} {c_ticks} {cs}\n".encode("ascii"))

    pairs_sha = digest.hexdigest()
    assert pairs_sha == "3ec4f29ca0ff6a98d766fe8545ed4ad96606db26f150cf398214609ceff45fbc"
    assert sum_ceil == 2209045034 and sum_cs75 == 2220768243
    assert ceil(257 * exact_sum) == 567724565387 <= 572283269120
    print(
        f"L341_ALL75_PASS: pairs=75/75 cases={total_cases} roundedValue_some={total_cases} max_site={global_max_site}"
    )
    print(
        f"L341_BUDGET: sum_ceil={sum_ceil} cs75_sum={sum_cs75} ceil_257_exactSum={ceil(257 * exact_sum)} sha256={pairs_sha}"
    )


if __name__ == "__main__":
    main()
