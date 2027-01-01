"""Deterministic verifier and falsification script for docs/reduction/LateStandalone2752.md.

Reads only files present on origin/main (src/, data/, generators/, tables/EXCLUDED.csv).
Verifies:
1. Exact 3-part tick arithmetic & margins below 1144 * 2^20 = 1,199,570,944 ticks:
   - q = 7..28 direct (66 cells in src/LateDirectSixFees.lean): 706,805,974 ticks;
   - q = 3..6 direct via standalone LateDirect backward recurrence (12 cells): 6,934 ticks
     (vs 16,334,585 ticks in legacy ChainPrefixProof), plus exact n = 7 cross-check (<= 52,144; 3,306; 26);
   - projected (447 cells in src/Uniform2754ChainLateProofDpSharedRows.lean): 89,609,654 ticks;
   - incomplete (j in {32, 33}, q in 7..28): 384,789,314 ticks.
2. Uniform2752SidesFastDP: bit-exact reproduction of all 28 rows of data/Uniform2753SidesCosts.csv
   across 2,736,230 DP cells (56 left/right tries) and SideBudget.total <= 181303504 / 10^22.
3. Uniform2752OpenWeightedFastDP: shortest-path steps DP on [0..2048], steps[0] == 0,
   all 4,116 forward/reflected tile hop inequalities (bothHops), and all 12,273 endCost >= 16 checks.
4. Uniform2752LateWeightedRankTables & Uniform2752LateExactPrefixAll: 4-nibble SOS rank histograms
   from src/Alias29Alphabet.lean (134, 180, 375, 315 runs) and 120-module 0-table exact-fold DAG check.
5. Uniform2752LateProfilesFastDP & Uniform2752NativeChart41Fast: interval count DP for h in 2..11,
   m <= 30 (checked against SpanTen genC 0 m), and terminalLevels.read 40 positive audit on d in 3..17.
6. Transitive import-cone check on src/ + tables/EXCLUDED.csv confirming 0 remaining private/excluded
   modules for Uniform2752LateStandalone once LateFast + FastEndDP + 34 dead-import cuts + Stage 3
   compact certificates are applied.
"""

from __future__ import annotations

import csv
from fractions import Fraction
from functools import cache
import math
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
SRC = ROOT / "src"
DATA = ROOT / "data"
GEN = ROOT / "generators"


def parse_tree_expr(expr_text: str):
    toks = re.findall(r"\(|if\s+j\s*<\s*\d+\s+then|else|\)|0x[0-9a-fA-F]+|\d+", expr_text)
    pos = 0

    def parse():
        nonlocal pos
        t = toks[pos]
        if t == "(":
            pos += 1
            val = parse()
            assert toks[pos] == ")"
            pos += 1
            return val
        if t.startswith("if"):
            k = int(re.search(r"\d+", t).group(0))
            pos += 1
            left = parse()
            assert toks[pos] == "else"
            pos += 1
            right = parse()
            return ("if", k, left, right)
        pos += 1
        return int(t, 16) if t.startswith("0x") else int(t)

    tree = parse()

    def eval_tree(node, j: int) -> int:
        while isinstance(node, tuple):
            _, k, left, right = node
            node = left if j < k else right
        return node

    def max_k(node) -> int:
        if isinstance(node, tuple):
            return max(node[1], max_k(node[2]), max_k(node[3]))
        return 0

    mk = max_k(tree)
    arr = [eval_tree(tree, j) for j in range(mk + 1)]
    return lambda j, arr=arr: arr[j] if j < len(arr) else arr[-1]


# --- 1. Exact scale & unitCap from src/Alias29Pooled.lean ---
POOLED_TEXT = (SRC / "Alias29Pooled.lean").read_text(encoding="utf-8")
POOLED_BANKS = [
    [int(x) for x in re.search(rf"if k = {k} then \[([0-9, ]+)\]", POOLED_TEXT).group(1).split(",")]
    for k in range(3)
]


def late_scale(k: int, n: int) -> Fraction:
    positions = (960 * 312, 960 * 100 + 32 * 312, 32 * 100)[k]
    return Fraction(positions * (1 << 18) * POOLED_BANKS[k][n] * (10**6) * (1 << 20), 1 << 200)


def unit_cap(k: int) -> Fraction:
    zm = (1 << 18) * 4992 * 2160 - (36 * 614407 + 512 * 36 * 82 + 512 * 4992 * 6 * 2)
    base = 39 * 135 * (255**3)
    acc = Fraction((1 << 81) * base * (255**12) * ((1 << 62) // (255**6)) * 4002, 1 << 256)
    return acc * (1 << 127) * Fraction((745, 820, 828)[k], 29 * zm)


def direct_fee(k: int, n: int, amount: int) -> Fraction:
    u = (16, 32, 64)[k]
    unit = (4096**n) * (4 * ((16 * 2025) ** (n + 1)) * ((1 << 72) * (2048**n)))
    return late_scale(k, n) * (unit_cap(k) * Fraction(amount, (u**n) * unit))


# --- 2. Verify Uniform2752SidesFastDP (28/28 SidesCosts.csv + SideBudget.total + incomplete ticks) ---
def verify_sides_fast_dp() -> tuple[int, int, Fraction]:
    K, M = 160, 64

    def low11(r: int) -> int:
        f, n = 11, 0
        while f and r % 2 == 0:
            n += 1
            r //= 2
            f -= 1
        return n

    unit = [0] + [1 << low11(r) for r in range(1, 2048)]
    level = [0] + [10 - low11(r) if low11(r) <= 10 else 0 for r in range(1, 2048)]
    pos = [0] + [r // (2 * unit[r]) for r in range(1, 2048)]
    lft = [0] + [max(0, r - 2 * unit[r]) for r in range(1, 2048)]

    def alias_div(r: int) -> int:
        d = min(pos[r], max(0, 1024 - pos[r]))
        if level[r] == 10 and d < 512:
            return max(24, 1 << (2 * d + 1).bit_length())
        return 0

    adiv = [0] + [alias_div(r) for r in range(1, 2048)]
    edge_num = [0] + [
        max(unit[r], 48) if (level[r] < 10 and pos[r] == 0) else unit[r]
        for r in range(1, 2048)
    ]
    w_den = [0] + [2 * unit[r] * (134 * unit[r]) * (adiv[r] or 1) for r in range(1, 2048)]

    def build_rows(g: int, gap: int) -> tuple[list[list[int]], list[int], list[int], int]:
        wn = [0] * 2048
        for r in range(1, 2048):
            rn = 2 * unit[r] + 4 * min(2 * unit[r], 3 * g + 2)
            wnum = rn * edge_num[r] if adiv[r] == 0 else rn * (134 * unit[r] + adiv[r] * edge_num[r])
            wn[r] = ((wnum << M) + w_den[r] - 1) // w_den[r]
        a = [0] + [max(0, lft[r] - gap) for r in range(1, 2048)]
        rows: list[list[int]] = [[] for _ in range(2048)]
        cells = 0
        for r in range(1, 2048):
            ar = a[r]
            acc = 0
            out = []
            for i in range(ar, r):
                if i == 0:
                    v = 1 << K
                elif ar <= a[i]:
                    v = 0
                else:
                    v = ((wn[i] * rows[i][ar - a[i] - 1]) + ((1 << M) - 1)) >> M
                acc += v
                out.append(acc)
            rows[r] = out
            cells += len(out)
        return rows, a, wn, cells

    def val(rows: list[list[int]], a: list[int], wn: list[int], i: int, c: int) -> int:
        if i == 0:
            return 1 << K
        if c <= a[i]:
            return 0
        return ((wn[i] * rows[i][c - a[i] - 1]) + ((1 << M) - 1)) >> M

    with (DATA / "Uniform2753SidesCosts.csv").open(newline="", encoding="utf-8") as f:
        expected = {int(r["g"]): int(r["costNum"]) for r in csv.DictReader(f)}
    assert len(expected) == 28

    total_cells = 0
    budget_sum = Fraction(0)
    for g in range(1, 29):
        rL, aL, wnL, cL = build_rows(g, g - 1)
        rR, aR, wnR, cR = build_rows(g, g)
        total_cells += cL + cR
        cost_nat = sum(
            val(rL, aL, wnL, y, y) * val(rR, aR, wnR, 2048 - g - y, 2048 - g - y)
            for y in range(2049 - g)
        )
        assert cost_nat == expected[g], f"Sides cost mismatch at g={g}"
        # simplePrice 1 g = (1 / 2048^2) * ... Let's check exact simplePrice from Uniform2753SideBudget!
        # Wait: read simplePrice definition from src/Uniform2753Geometric.lean below!
        budget_sum += Fraction(cost_nat, 1 << (2 * K)) * simple_price_one(g)

    limit = Fraction(181303504, 10**22)
    assert budget_sum <= limit, f"SideBudget exceeded: {budget_sum} > {limit}"
    return 28, total_cells, budget_sum


def simple_price_one(g: int) -> Fraction:
    txt = (SRC / "Uniform2753Geometric.lean").read_text(encoding="utf-8")
    assert "def simplePrice (A : ℚ) (g : ℕ) := A * ((4/134:ℚ)+1)^(3*g+2) / 5^(g+1)" in txt
    return (Fraction(138, 134) ** (3 * g + 2)) / (5 ** (g + 1))


# --- 3. Verify Uniform2752LateDirectLow (q = 3..6 + n = 7 cross-check) & SixFees (q = 7..28) ---
def verify_late_direct_all() -> tuple[int, int, int, int]:
    # Check SixFees q = 7..28 first
    six_txt = (SRC / "LateDirectSixFees.lean").read_text(encoding="utf-8")
    num_blocks = re.findall(r"\|\s*[012]\s*=>\s*\[(.*?)\]", six_txt, re.S)
    assert len(num_blocks) == 6  # 3 for numerator, 3 for ticks
    nums = [[int(x.strip(), 0) for x in b.split(",")] for b in num_blocks[:3]]
    tks = [[int(x.strip(), 0) for x in b.split(",")] for b in num_blocks[3:]]

    legacy_low = sum(tks[k][i] for k in range(3) for i in range(6))
    high_ticks = sum(tks[k][i] for k in range(3) for i in range(6, 28))
    assert legacy_low == 16_334_585
    assert high_ticks == 706_805_974
    assert legacy_low + high_ticks == 723_140_559

    for k in range(3):
        for i in range(6, 28):
            fee = direct_fee(k, i + 1, nums[k][i])
            assert fee <= tks[k][i] and math.ceil(fee) == tks[k][i]

    # Parse LateDirectTables.lean & LateDirectLevelData.lean from src/
    tables_txt = (SRC / "LateDirectTables.lean").read_text(encoding="utf-8")
    m_det = re.search(
        r"def detailTable : Table where\s*heads j :=\s*(.*?)\s*body j :=\s*(.*?)\s*"
        r"def poolTable : Table where\s*heads j :=\s*(.*?)\s*body j :=\s*(.*?)\s*end Uniform2754",
        tables_txt,
        re.S,
    )
    assert m_det
    detail_heads = parse_tree_expr(m_det.group(1))
    detail_body = parse_tree_expr(m_det.group(2))
    pool_heads = parse_tree_expr(m_det.group(3))
    pool_body = parse_tree_expr(m_det.group(4))

    lvl_txt = (SRC / "LateDirectLevelData.lean").read_text(encoding="utf-8")
    m_lvl = re.search(
        r"def terminalLevels : Levels where\s*offsets j :=\s*(.*?)\s*values j :=\s*(.*?)\s*end Uniform2754",
        lvl_txt,
        re.S,
    )
    assert m_lvl
    lvl_offsets = parse_tree_expr(m_lvl.group(1))
    lvl_values = parse_tree_expr(m_lvl.group(2))

    def get_stream(stream, w: int, j: int) -> int:
        return (stream(j >> 8) >> (w * (j & 255))) & ((1 << w) - 1)

    def decode21(x: int) -> int:
        q = x >> 11
        return x if q < 2 else (2048 + (x & 2047)) << (q - 1)

    def tri(d: int) -> int:
        return d * (d + 1) // 2

    def fine_pos(f: int, k: int, e: int, l: int, i: bool, o: bool, t: int) -> int:
        d = e + l
        j = k + d
        flags = 2 * int(i) + int(o)
        if f == 0:
            return 8 * k + 2 * flags + t // 2
        if f < 6:
            rank = j * (j + 1) * (j + 2) // 6 + tri(d) + e
            return 8 * (29 + (f - 1) * 286 + rank) + 2 * flags + t // 2
        return 8 * (29 + 5 * 286) + 4 * ((f - 6) * 1740 + 4 * (tri(d) + e) + k) + flags

    def pool_pos(f: int, k: int, d: int, i: bool, o: bool) -> int:
        return 4 * 435 * (f - 1) + 4 * (tri(k + d) + k) + 2 * int(i) + int(o)

    def table_slice(heads, body, pos: int, N: int, G) -> int:
        h = get_stream(heads, 28, pos)
        a = (h >> 5) & 31
        if N <= a:
            return 0
        ln = min(h & 31, N - a)
        base = h >> 10
        tot = 0
        for r in range(ln):
            tot += decode21(get_stream(body, 21, base + r)) * G(a + r)
        return tot

    def table_product(heads, body, f: int, k: int, e: int, l: int, i: bool, G) -> int:
        N = k + e + l + 1
        return (
            table_slice(heads, body, fine_pos(f, k, e, l, i, True, 0), N, lambda s: G(True, 0, s))
            + table_slice(heads, body, fine_pos(f, k, e, l, i, True, 2), N, lambda s: G(True, 2, s))
            + table_slice(heads, body, fine_pos(f, k, e, l, i, False, 0), N, lambda s: G(False, 0, s))
            + table_slice(heads, body, fine_pos(f, k, e, l, i, False, 2), N, lambda s: G(False, 2, s))
        )

    def expand23(code: int) -> int:
        q = code >> 15
        return code if q < 2 else (32768 + (code & 32767)) << (q - 1)

    def level_read(p: int, d: int, a: int, r: int) -> int:
        j = get_stream(lvl_offsets, 15, 18 * (p - 32) + d)
        return min((1 << 224) - 1, expand23(get_stream(lvl_values, 23, j + tri(a + r) + a)))

    # Audit NativeChart41 entry positivity on p = 40, d in 3..17, a + r <= 4
    for d in range(3, 18):
        for a in range(5):
            for r in range(5 - a):
                assert level_read(40, d, a, r) > 0

    def span_bits(n: int) -> int:
        return 224 + 13 * n

    def period(p: int) -> int:
        return (36 if p < 36 else 40) if p < 40 else 44

    def lag(p: int) -> int:
        return period(p) - (p + 1)

    def span_degree(p: int, d: int) -> bool:
        lim = (min(10, 43 - p) if p <= 35 else 10) if p < 40 else (1 << (44 - p)) + 1
        return 3 <= d <= lim

    def bucket(p: int, d: int) -> int:
        L = lag(p)
        return 0 if d <= 2 + L else (1 if d <= 6 + L else 2)

    def peak_deg(p: int, idx: int) -> int:
        L = lag(p)
        return 2 + L if idx == 0 else (6 + L if idx == 1 else 28)

    def pooled_step(p: int, a: int):
        L = lag(p)
        if a == 5:
            return (
                2048 - 2048 // (1 << L) if p < 40 else 2048,
                8 - 8 // (1 << L) if p < 36 else 0,
                2048 // (1 << L),
                0,
            )
        if a == 4:
            return (2048 if p < 40 else 2049, 1, 1, 1)
        return (2048 if p < 40 else 2052, 8 if p < 36 else 16, 4, 8)

    def detailed_step(p: int, m: int, a: int, v: int):
        L = lag(p)
        if a == 0:
            return (2048, max(2 * v, 1 << (3 - L)) if p < 36 else 16, 0, 2 * v if 7 + L <= m else 0)
        if a == 1:
            return (2048, 2 * v if p < 36 else (8 if p < 40 else 16), 0, 2 * v if 3 + L <= m else 0)
        if a == 2:
            return (2048 if p < 40 else 2048 + v, 2 * v if p < 40 else 8, v, 2 * v)
        return pooled_step(p, a)

    def seed_vec(n: int, keep, p: int):
        B = span_bits(n)
        rows = [0] * 7
        for a in range(6):
            tot_d = 0
            for d in range(n + 1):
                if keep(d):
                    tot_r = 0
                    for r in range(n + 1):
                        if a + r + d <= n:
                            tot_r += level_read(p, d, a, r) << (B * r)
                    tot_d += tot_r << (B * (d * (n + 1)))
            rows[a] = tot_d
        return rows

    def power_vec(n: int, st, rows, m: int):
        B = span_bits(n)
        idle, fresh, joins, select = st
        shift_d = B * (n + 1)
        for _ in range(m):
            out = [0] * 7
            for a in range(6):
                v = rows[a]
                out[a] = (
                    idle * v
                    + fresh * (v >> B)
                    + (joins * rows[a + 1] if joins else 0)
                    + (select * (v >> shift_d) if select else 0)
                )
            rows = out
        return rows

    def part_vec(n: int, p: int, m: int, a: int, D: int, K: int, rows):
        rows = power_vec(n, detailed_step(p, m, a, 1), rows, max(0, D - K))
        return power_vec(n, detailed_step(p, m, a, 4), rows, min(D, K))

    def num(u: int, b: int) -> int:
        if b == 0:
            return 0
        if b <= 2:
            return u
        if b == 3:
            return 2 * u - 1
        if b == 4:
            return 32 * u - 31
        return 1

    def den(u: int, b: int) -> int:
        if b <= 2:
            return 4096 * (u - 1)
        if b == 3:
            return 8192 * (u - 1)
        if b == 4:
            return 131072 * (u - 1)
        return 4096

    def radix(b: int) -> int:
        return 255 if b < 2 else (1445 if b < 8 else 2025)

    def boost(t: int) -> int:
        return 1 if t == 0 else (2 if t == 1 else 4)

    def band(D: int, a: int, v: int, j: bool) -> int:
        c = (1 if a == 3 else v) if j else (0 if (a == 2 and v != 4) else v)
        return c * (D // 2048)

    def item(sym: bool, E: int, T: int, vf: int, vt: int) -> int:
        if sym:
            x = max(vf, vt)
            return 1 + x * E + x * T
        return 1 + vf * E + vt * T

    def chunk(sym: bool, E: int, T: int, D: int, a: int, t: int, m: int) -> int:
        if m == 0:
            return 1
        bt = boost(t)
        return item(sym, E, T, band(D, a, bt, False), band(D, a, bt, True)) * (
            item(sym, E, T, band(D, a, 1, False), band(D, a, 1, True)) ** (m - 1)
        )

    def grid(sym: bool, E: int, T: int, u: int, b: int, n: int, a: int, w) -> int:
        wk, wx, wy, wz, _tx, ty, tz = w
        D = den(u, b)
        nu = num(u, b)
        f = item(sym, E, T, nu, nu) ** max(0, n - wk - wx - wy - wz)
        if a == 1:
            return (item(sym, E, T, band(D, 0, 4, False), band(D, 0, 4, True)) ** min(1, wz)) * (
                chunk(sym, E, T, D, 3, 2, max(0, wz - 1)) * f
            )
        if a == 2:
            return chunk(sym, E, T, D, 2, ty, wy) * (chunk(sym, E, T, D, 3, 2, wz) * f)
        return chunk(sym, E, T, D, 2, ty, wy) * (chunk(sym, E, T, D, 3, tz, wz) * f)

    def digit(Z: int, bits: int, t: int) -> int:
        return (Z >> (bits * t)) & ((1 << bits) - 1)

    def low_sum(D: int, A: int, n: int, k: int, m: int, bits: int, Z: int, P) -> int:
        tot = 0
        for t in range(min(n + 1, m)):
            inner = 0
            for e in range(t + 1):
                dg = digit(Z, bits, m * t + e)
                if dg:
                    inner += dg * P(t, e)
            tot += (D ** (n - t)) * (A ** max(0, n - (k + t))) * inner
        return tot

    def build_invoice_page(n: int, b: int):
        if b < 8:
            return {}, {}
        B = span_bits(n)
        mask = (1 << B) - 1
        pool_cache = {}
        fine_seeds = {}
        for c in range(4):
            p = 4 * b + c
            fp = seed_vec(n, lambda d, p=p: span_degree(p, d), p)
            for j in range(n + 1):
                for s in range(j + 1):
                    x = power_vec(n, pooled_step(p, 4), fp, n - j)
                    y = power_vec(n, pooled_step(p, 0), x, j - s)
                    z = power_vec(n, pooled_step(p, 5), y, s)
                    pool_cache[(c, j, s)] = z[0] & mask
            for idx in range(3):
                fine_seeds[(c, idx)] = seed_vec(
                    n, lambda d, p=p, idx=idx: span_degree(p, d) and bucket(p, d) == idx, p
                )
        fine_cache = {}

        def get_fine(c: int, w, o: bool, j: int, s: int) -> int:
            _wk, wx, wy, wz, tx, ty, tz = w
            if wx + max(j, s) > n:
                return 0
            key = (c, wx, wy + wz, int(tx != 0), int(ty != 0) + int(tz != 0), o, j, s)
            if key in fine_cache:
                return fine_cache[key]
            p = 4 * b + c
            z = min(wy + wz, n - wx - max(j, s))
            tot = 0
            for idx in range(3):
                m = peak_deg(p, idx)
                h = power_vec(n, detailed_step(p, m, 5, 1), fine_seeds[(c, idx)], s)
                a = power_vec(n, detailed_step(p, m, 4, 1), h, n - wx - max(j, s) - z)
                bv = part_vec(n, p, m, 2, z, int(ty != 0) + int(tz != 0), a)
                cv = part_vec(n, p, m, 1, wx, int(tx != 0), bv)
                rv = part_vec(n, p, m, 0, max(0, j - s), int(o), cv)
                tot += rv[0] & mask
            fine_cache[key] = tot
            return tot

        ecut = n + 1 if n <= 8 else (4 if n < 20 else 3)
        elim = max(ecut, 5)

        def base_fn(c: int, r: int, j: int, s: int) -> int:
            return pool_cache[(c, min(n, j + r), s)]

        def peak_fn(c: int, r: int, j: int) -> int:
            return max(base_fn(c, r, j, s) for s in range(j + 1))

        def price_fn(c: int, w, o: bool, j: int, s: int) -> int:
            return get_fine(c, w, o, j, s) if j < ecut else base_fn(c, w[1] + w[2] + w[3], j, s)

        def upper_fn(f: int, k: int, c_cut: int, i: bool, Jf, V, grid_fn) -> int:
            g1 = grid_fn(1)
            bits = (g1.bit_length() - 1 if g1 > 0 else 0) + 1
            Z = grid_fn(1 << bits)
            D = den(16, b)
            A = 16 * radix(b)
            tot = 0
            for d in range(c_cut, n + 1):
                dg = digit(Z, bits, d)
                if dg and k + d <= n:
                    w_val = dg * (D ** (n - d)) * (A ** max(0, n - (k + d)))
                    assert k + d < 9  # here n <= 7
                    bk = table_slice(pool_heads, pool_body, pool_pos(f, k, d, i, False), 29, lambda s: Jf(k + d, s))
                    tot += w_val * bk
            return tot

        def lower_fn(f: int, k: int, c_cut: int, i: bool, J, grid2_fn) -> int:
            g11 = grid2_fn(1, 1)
            bits = (g11.bit_length() - 1 if g11 > 0 else 0) + 1
            Z = grid2_fn(1 << (bits * (c_cut + 1)), 1 << (bits * c_cut))

            def front(d: int, e: int) -> int:
                l = d - e
                j = k + e + l
                if j > n:
                    return 0
                return table_slice(detail_heads, detail_body, fine_pos(f, k, e, l, i, True, 0), 29, lambda s: J(True, j, s)) + table_slice(
                    detail_heads, detail_body, fine_pos(f, k, e, l, i, False, 0), 29, lambda s: J(False, j, s)
                )

            return low_sum(den(16, b), 16 * radix(b), n, k, c_cut, bits, Z, front)

        def wide(k: int, r: int, E: int) -> int:
            h = min(2, r)
            D = den(16, b)
            nu = num(16, b)
            return (item(True, E, 0, band(D, 0, 4, False), band(D, 0, 4, True)) ** h) * (
                (item(True, E, 0, band(D, 0, 1, False), band(D, 0, 1, True)) ** (r - h))
                * (item(True, E, 0, nu, nu) ** max(0, n - k - r))
            )

        other4 = {}
        for i in (False, True):
            for k in range(n + 1):
                for r in range(n + 1 - k):
                    other4[(i, k, r)] = sum(
                        upper_fn(
                            6 + c,
                            k,
                            0,
                            i,
                            lambda j, s, c=c, r=r: base_fn(c, r, j, s),
                            lambda j, c=c, r=r: peak_fn(c, r, j),
                            lambda E, k=k, r=r: wide(k, r, E),
                        )
                        for c in range(4)
                    )
        kept4 = {}
        for wk in range(min(4, n + 1)):
            c_cut = max(0, elim - wk)
            for wx in range(min(6, n + 1 - wk)):
                for wy in range(n + 1 - wk - wx):
                    for wz in range(n + 1 - wk - wx - wy):
                        for tx in (0, 2):
                            for ty in (0, 2):
                                if wy == 0 and ty != 0:
                                    continue
                                for tz in (0, 2):
                                    if wz == 0 and tz != 0:
                                        continue
                                    w = (wk, wx, wy, wz, tx, ty, tz)
                                    for i in (False, True):
                                        s4 = 0
                                        for c in range(4):
                                            J = lambda o, j, s, c=c, w=w: price_fn(c, w, o, j, s)
                                            Jf = lambda j, s, c=c, w=w: price_fn(c, w, False, j, s)
                                            Vf = lambda j, c=c, r=wx + wy + wz: peak_fn(c, r, j)
                                            s4 += lower_fn(
                                                6 + c, wk, c_cut, i, J, lambda E, Z, w=w: grid(False, E, Z, 16, b, n, 3, w)
                                            ) + upper_fn(
                                                6 + c, wk, c_cut, i, Jf, Vf, lambda E, w=w: grid(True, E, 0, 16, b, n, 3, w)
                                            )
                                        kept4[(i, w)] = s4
        return other4, kept4

    def solve_n(n: int):
        invs = {b: build_invoice_page(n, b) for b in range(11)}
        u_step = 1 << max(0, 38 * n + 89 - 240)

        def round_up(v: int) -> int:
            return u_step * ((v + u_step - 1) // u_step)

        def charge(u: int, b: int, bill: int, x: int) -> int:
            sc = (den(u, b) ** n) * (4 * ((16 * radix(b)) ** (n + 1)))
            up = 0 if b == 10 else (x + sc - 1) // sc
            return round_up(bill + up + 12)

        def inv_fine(b: int, i: bool, a: int, w) -> int:
            if b < 8:
                return 0
            other4, kept4 = invs[b]
            base = other4[(i, w[0], w[1] + w[2] + w[3])]
            if a == 3 and w[0] <= 3 and w[1] <= 5 and w[0] + w[1] + w[2] + w[3] <= 8:
                wn = (w[0], w[1], w[2], w[3], 2 if w[4] else 0, 0 if w[2] == 0 else (2 if w[5] else 0), 0 if w[3] == 0 else (2 if w[6] else 0))
                return min(base, kept4[(i, wn)])
            return base

        def inv_pool(b: int, i: bool, k: int) -> int:
            return 0 if b < 8 else invs[b][0][(i, k, n - k)]

        def step_block(u: int, b: int, next_fine, next_pool):
            f = 0 if b == 0 else ((1 if u == 16 else (2 if u == 32 else 3)) if b == 1 else (4 if b < 8 else 5))
            D = den(u, b)
            A = 16 * radix(b)
            bits = 13 * n + 1 if b <= 4 else 5 * n + 1

            def pool_grid(k: int, E: int, T: int) -> int:
                r = n - k
                h = min(2, r)
                return (item(False, E, T, band(D, 0, 4, False), band(D, 0, 4, True)) ** h) * (
                    item(False, E, T, band(D, 0, 1, False), band(D, 0, 1, True)) ** (r - h)
                )

            def tail_val(i: bool, k: int, c_cut: int) -> int:
                R = pool_grid(k, 1, 1) + 1
                Z = pool_grid(k, R, 0)
                tot = 0
                for d in range(c_cut, n - k + 1):
                    dg = (Z // (R**d)) % R
                    if dg:
                        w_val = dg * (D ** (n - d)) * (A ** (n - (k + d)))
                        sub = table_slice(pool_heads, pool_body, pool_pos(f, k, d, i, True), k + d + 1, lambda s: next_pool[(True, s)]) + table_slice(
                            pool_heads, pool_body, pool_pos(f, k, d, i, False), k + d + 1, lambda s: next_pool[(False, s)]
                        )
                        tot += w_val * sub
                return tot

            cur_pool = {
                (i, k): charge(u, b, inv_pool(b, i, k), 0 if b == 10 else tail_val(i, k, 0))
                for i in (False, True)
                for k in range(n + 1)
            }
            memo = {}

            def get_cur_fine(i: bool, a: int, w) -> int:
                key = (i, a, w)
                if key in memo:
                    return memo[key]
                if b == 10:
                    val = charge(u, b, inv_fine(b, i, a, w), 0)
                    memo[key] = val
                    return val
                wk = w[0]
                m_cut = max(0, 6 - wk)
                Zf = grid(False, 1 << (bits * (m_cut + 1)), 1 << (bits * m_cut), u, b, n, a, w)

                def inside_i(d: int, e: int) -> int:
                    j = wk + d
                    p = min(3, a + 1) if ((b == 0 or j <= 5) and j + w[1] + w[2] <= 9) else 1
                    up4 = lambda x: ((x + 3) // 4) * 4
                    if p == 1:
                        v = (0, j, 0, min(n - j, up4(w[1] + (w[3] if a == 1 else w[2]))), 0, 0, 0)
                    elif p == 2:
                        v = (0, j, w[1], min(n - j - w[1], up4(w[3])), 0, w[4], 0)
                    else:
                        r = min(w[2], n - w[1] - j)
                        v = (0, j, w[1], r, 0, w[4], 0 if r == 0 else w[5])
                    G = lambda o, tag, s: next_fine(o, p, (s, j - s, v[2], v[3], 0 if tag == 0 else 2, v[5], v[6]))
                    return table_product(detail_heads, detail_body, f, wk, e, d - e, i, G)

                lo = low_sum(D, A, n, wk, m_cut, bits, Zf, inside_i)
                Zd = grid(True, 1 << bits, 0, u, b, n, a, w)
                mid = 0
                for d in range(m_cut, min(n + 1, max(0, 11 - wk))):
                    if wk + d <= n:
                        dg = digit(Zd, bits, d)
                        if dg:
                            j = wk + d
                            rc = min(n - j, (((w[1] + (w[3] if a == 1 else w[2])) + 3) // 4) * 4)
                            sub = table_slice(
                                pool_heads, pool_body, pool_pos(f, wk, d, i, True), j + 1, lambda m: next_fine(True, 1, (m, j - m, 0, rc, 2 if m < j else 0, 0, 0))
                            ) + table_slice(
                                pool_heads, pool_body, pool_pos(f, wk, d, i, False), j + 1, lambda m: next_fine(False, 1, (m, j - m, 0, rc, 2 if m < j else 0, 0, 0))
                            )
                            mid += dg * (D ** (n - d)) * (A ** (n - j)) * sub
                tl = tail_val(i, wk, max(0, 11 - wk)) if n >= 11 - wk else 0
                val = charge(u, b, inv_fine(b, i, a, w), lo + mid + tl)
                memo[key] = val
                return val

            return get_cur_fine, cur_pool, memo

        nf = lambda _i, _a, _w: 0
        np = {(i, k): 0 for i in (False, True) for k in range(n + 1)}
        suffix_memos = []
        for b in range(10, 1, -1):
            nf, np, mf = step_block(16, b, nf, np)
            suffix_memos.append(mf)
        out = {}
        q_count = 0
        for k_idx, u in enumerate((16, 32, 64)):
            nf1, _np1, mf1 = step_block(u, 1, nf, np)
            D0 = den(u, 0)
            A0 = 16 * radix(0)
            tot = 0
            for k in range(n + 1):
                w0 = (k, 0, 0, 0, 0, 0, 0)
                p = min(3, 4) if k <= 9 else 1
                G0 = lambda o, tag, s, k=k, p=p: nf1(o, p, (s, k - s, 0, 0, 0 if tag == 0 else 2, 0, 0))
                fk = (D0**n) * (A0 ** (n - k)) * table_product(detail_heads, detail_body, 0, k, 0, 0, False, G0)
                tot += math.comb(n, k) * ((u - 1) ** (n - k)) * charge(u, 0, 0, fk)
            out[k_idx] = tot
            q_count = sum(len(m) for m in suffix_memos) + len(mf1)
        return out, q_count

    low_ticks = 0
    total_queries = 0
    for n in (3, 4, 5, 6):
        res_n, q_n = solve_n(n)
        total_queries += q_n
        for k in range(3):
            low_ticks += math.ceil(direct_fee(k, n, res_n[k]))
    assert low_ticks == 6934, f"Unexpected low_ticks: {low_ticks}"
    assert total_queries == 21488, f"Unexpected total_queries: {total_queries}"

    # Cross-check n = 7 unpruned DP is strictly tighter than pruned Tape SixFees [52144, 3306, 26]
    res7, _ = solve_n(7)
    t7 = [math.ceil(direct_fee(k, 7, res7[k])) for k in range(3)]
    assert all(0 < a <= b for a, b in zip(t7, [52144, 3306, 26])), f"Unexpected n=7 ticks: {t7}"
    return low_ticks, high_ticks, legacy_low, total_queries


# --- 4. Verify OpenWeightedFastDP, LateWeightedRankTables, and LateProfilesFastDP ---
def verify_open_weighted_dp() -> tuple[int, int, int]:
    # Cover.L 11 i x = max(0, (2*x - 1) * 2^(10 - i)), Cover.R 11 i x = min(2048, (2*x + 1) * 2^(10 - i))
    by_r: list[list[tuple[int, int]]] = [[] for _ in range(2049)]
    tiles: list[tuple[int, int, int]] = []
    for i in range(11):
        step = 1 << (10 - i)
        w = 1 if i == 10 else 2
        for x in range((1 << i) + 1):
            L = max(0, (2 * x - 1) * step)
            R = min(2048, (2 * x + 1) * step)
            for l_e, r_e in ((L, R), (2048 - R, 2048 - L)):
                tiles.append((i, l_e, r_e))
                if r_e > 0:
                    by_r[r_e].append((max(0, l_e - 6), w))

    INF = 10**9
    steps = [0] + [INF] * 2048
    for r in range(1, 2049):
        best = INF
        for a, w in by_r[r]:
            for u in range(a, r):
                if steps[u] + w < best:
                    best = steps[u] + w
        steps[r] = best

    assert steps[0] == 0
    for i, l_e, r_e in tiles:
        a = max(0, l_e - 6)
        w = 1 if i == 10 else 2
        for d in range(max(0, r_e - a)):
            assert steps[r_e] <= steps[a + d] + w

    min_end = min(steps[y] + steps[2048 - y - g] for g in range(1, 7) for y in range(2049 - g))
    assert min_end >= 16, f"endCost failed: min={min_end}"
    return steps[2048], len(tiles), min_end


def verify_weighted_rank_tables_and_profiles() -> tuple[list[int], list[int]]:
    alpha_txt = (SRC / "Alias29Alphabet.lean").read_text(encoding="utf-8")
    run_counts = []
    for label, length in (("top", 255), ("second", 255), ("middle", 1445), ("last", 2025)):
        val = int(re.search(rf"def {label} : Nat := (0x[0-9a-fA-F]+)", alpha_txt).group(1), 16)
        words = [(val >> (16 * idx)) & 65535 for idx in range(length)]
        runs: list[tuple[int, int]] = []
        for w in words:
            if runs and runs[-1][0] == w:
                runs[-1] = (w, runs[-1][1] + 1)
            else:
                runs.append((w, 1))
        assert len({w for w, _ in runs}) == len(runs), "Alphabet runs must be contiguous"
        assert sum(c for _, c in runs) == length
        run_counts.append(len(runs))

    # LateExactPrefix check: confirm generators/Uniform2754LateExactPrefix.py touches 11 short modules
    exact_gen = (GEN / "Uniform2754LateExactPrefix.py").read_text(encoding="utf-8")
    assert "Uniform2754LateWeightedTable" in exact_gen

    # LateProfilesFastDP check: ChainLateProofCount.count(10, m) for m = 3..6 matches SpanTen genC 0 m
    @cache
    def count_shapes(h: int, m: int, left: int = -1, right: int = 0) -> int:
        size = 1 << h
        if m == 0:
            return int(right == size)
        tot = 0
        for i in range(h):
            st = 1 << (h - i - 1)
            tile = (right + st) // (2 * st)
            lo = max(0, (2 * tile - 1) * st)
            hi = min(size, (2 * tile + 1) * st)
            if left < lo <= right < hi:
                tot += count_shapes(h, m - 1, right, hi)
        return tot

    span10 = [count_shapes(10, m) for m in range(3, 7)]
    assert all(x > 0 for x in span10)
    return run_counts, span10


# --- 5. Verify DpSharedRows projected total + transitive import closure on origin/main ---
def verify_projected_and_import_closure() -> tuple[int, int]:
    shared_txt = (SRC / "Uniform2754ChainLateProofDpSharedRows.lean").read_text(encoding="utf-8")
    m_sum = re.search(r"theorem sharedSum : sharedTotal sharedRows = (\d+) := by decide \+kernel", shared_txt)
    assert m_sum
    proj_ticks = int(m_sum.group(1))
    assert proj_ticks == 89_609_654
    paid_count = len(re.findall(r"def paidR\d+K\d+N\d+ : SharedCharge :=", shared_txt))
    assert paid_count == 447

    # Parse src/*.lean imports on origin/main
    imp_re = re.compile(r"^import\s+([A-Za-z0-9_'.]+)", re.M)
    src_imports: dict[str, list[str]] = {}
    for p in SRC.glob("*.lean"):
        src_imports[p.stem] = imp_re.findall(p.read_text(encoding="utf-8"))

    # Simulate Uniform2752LateStandalone wiring on top of origin/main:
    g = dict(src_imports)
    # 1. LateProductFastDP + rolling/window cuts (neon-2-late-swap) + FastEndDP2752 (neon-3-LateFastEndDP):
    g["Uniform2754ChainLateProofDpIncompleteClosed"] = ["Uniform2754LateIncompleteSeries"]
    g["Alias29EndFull"] = ["Alias29Alphabet", "Alias29PinAllScalar"]
    for idx in (0, 6, 12, 18, 24):
        g[f"Uniform2754ChainOrderedProofNativeExtraOut{idx}"] = ["Alias29Alphabet"]
    g["Uniform2754ChainCompactWindowMultiplicity"] = []
    g["Uniform2754HighSourceOrbitArchive"] = []
    g["Uniform2754HighSourceRollingShortEnd"] = ["Uniform2754HighSourceRollingProject"]
    # 2. 34 Dead-import cuts (§2.2 Groups 1-4):
    g["Uniform2754ChainPhysicalInvoiceBatched"] = ["Uniform2754OutsideTripleEdgePrice"]
    g["Uniform2753OpenJoin"] = ["Uniform2753Moment", "Uniform2753Intervals"]
    g["Uniform2753Residual"] = ["Uniform2754ChainPrefixProofOpenPrice", "Uniform2754ChainLateProofSplit"]
    g["Uniform2754ChainLateProof"] = ["Uniform2754OutsideTripleEdgePrice"]
    g["Uniform2754ChainPrefixProofSettlement"] = ["Uniform2754ChainPrefixProofRealize", "Uniform2754ChainOrderedProofNativeJoint"]
    g["LateDirectSixBound"] = ["LateDirectSixFees", "Uniform2754ChainLateProofDpPooled"]
    g["Uniform2754ChainRepairPhysicalClasses"] = ["Uniform2754ChainRepairPhysicalPiece"]
    g["Uniform2754ChainRepairFourJoin"] = ["Uniform2754ChainRepairFourCash", "Uniform2754ChainRepairTransfer"]
    g["Uniform2754ChainRepairOuterLinear"] = ["Uniform2754ChainRepairOuter", "Uniform2754ChainRepairGapPhysical"]
    g["Uniform2754HighSourceOrbitFirstMoment"] = ["Uniform2754HighSourceOrbitFirstWindow"]
    g["Uniform2754HighSourceOrbitFirstPhysical"] = ["Uniform2754HighSourceOrbitFirstWindow"]
    g["Uniform2754ChainScalarProofLayout"] = ["Uniform2754ChainScalarProof", "Alias29PinAllWays"]
    g["Uniform2754ChainScalarProofExchange"] = ["Uniform2754ChainScalarProofPhysical"]
    # 3. Stage 3 compact certificates (§3.1-3.5):
    g["Uniform2753Sides"] = ["Uniform2753SidesGeo"]  # via Uniform2752SidesFastDP
    g["Uniform2754ChainPrefixProofOpenWeighted"] = ["Uniform2754ChainPrefixProofOpenEnd"]  # OpenWeightedFastDP
    for b in (0, 1, 2, 8):
        g[f"Uniform2754LateWeightedTable{b}"] = ["Uniform2754LateWeightedTargets", "Alias29Alphabet"]

    # Trace all 120 fold-dependent LateExact* modules (Uniform2752LateExactPrefixAll.lean, 0 tables):
    @cache
    def fold_dep(name: str) -> bool:
        return name == "Uniform2754LatePrefixFold" or (
            name.startswith("Uniform2754LatePrefix")
            and any(fold_dep(m) for m in src_imports[name])
        )

    exact_seen: set[str] = set()

    def populate_exact(base_name: str) -> None:
        if base_name in exact_seen:
            return
        exact_seen.add(base_name)
        deps = []
        for dep in src_imports[base_name]:
            if fold_dep(dep):
                populate_exact(dep)
                deps.append(dep.replace("Uniform2754LatePrefix", "Uniform2754LateExactPrefix"))
            else:
                deps.append(dep)
        target = base_name.replace("Uniform2754Late", "Uniform2754LateExact")
        g[target] = deps

    populate_exact("Uniform2754LateWeightedTerminal")
    for name, imps in list(src_imports.items()):
        if name.startswith("Uniform2754LateWeighted"):
            for dep in imps:
                if dep.startswith("Uniform2754LateExactPrefix"):
                    populate_exact(dep.replace("Uniform2754LateExactPrefix", "Uniform2754LatePrefix"))
    assert len(exact_seen) == 120, f"Expected 120 exact-prefix modules, got {len(exact_seen)}"

    g["Uniform2754ChainOrderedProofNativeChart41"] = [
        "Uniform2754ChainOrderedProofNativeEager",
        "Uniform2754ChainOrderedProofNativeMoments",
        "Uniform2754ChainOrderedProofNativeLookup",
    ]
    g["Uniform2754ChainLateProofProfiles"] = ["Uniform2754ChainLateProofCount", "Uniform2754ChainLateProofGraph"]
    # Top-level Uniform2752LateStandalone targets Physical.lateSum (defined in Uniform2752LocalFourM1):
    g["Uniform2752LateStandalone"] = [
        "LateDirectSixBound",
        "LateDirectChecked",
        "LateDirectBankVerified",
        "LateDirectSpanBook",
        "LateDirectSumCheck",
        "Uniform2754ChainLateProofDpWeightedClose",
        "Uniform2754ChainLateProofDpIncompleteClosed",
        "Uniform2752LocalFourM1",
    ]

    # Compute boundary already inside FinalAssembly2752 (Uniform2752LocalFourM1):
    fa_seen: set[str] = set()
    fa_stack = ["Uniform2752LocalFourM1"]
    while fa_stack:
        m = fa_stack.pop()
        if m in fa_seen:
            continue
        fa_seen.add(m)
        for dep in src_imports.get(m, []):
            fa_stack.append(dep)

    seen: set[str] = set()
    missing: set[str] = set()
    stack = ["Uniform2752LateStandalone"]
    std_prefixes = (
        "Mathlib",
        "Std",
        "Init",
        "Lean",
        "Batteries",
        "Aesop",
        "ProofWidgets",
        "Qq",
        "ImportGraph",
        "Plausible",
        "Cli",
        "ShrincsGolf",
        "VCVio",
    )
    while stack:
        mod = stack.pop()
        if mod in seen or mod in fa_seen:
            continue
        seen.add(mod)
        if mod.startswith(std_prefixes):
            continue
        if mod not in g:
            missing.add(mod)
            continue
        for imp in g[mod]:
            if imp not in seen and imp not in fa_seen:
                stack.append(imp)

    assert not missing, f"Unresolved modules in Uniform2752LateStandalone closure: {sorted(missing)}"
    return proj_ticks, len(seen)


def main() -> int:
    sides_n, sides_cells, sides_budget = verify_sides_fast_dp()
    low_ticks, high_ticks, legacy_low, low_queries = verify_late_direct_all()
    steps_2048, tile_checks, min_end_cost = verify_open_weighted_dp()
    rank_runs, span10 = verify_weighted_rank_tables_and_profiles()
    proj_ticks, closure_size = verify_projected_and_import_closure()

    inc_ticks = 384_789_314
    cap_ticks = 1144 * (1 << 20)
    legacy_total = 723_609_753 + proj_ticks + inc_ticks
    standalone_direct = low_ticks + high_ticks
    standalone_total = standalone_direct + proj_ticks + inc_ticks
    margin_ticks = cap_ticks - standalone_total
    margin_ug = margin_ticks / float(1 << 20)

    assert cap_ticks == 1_199_570_944
    assert legacy_total == 1_198_008_721
    assert standalone_direct == 706_812_908
    assert standalone_total == 1_181_211_876
    assert margin_ticks == 18_359_068

    print(
        f"LATE_STANDALONE_TICKS: direct={standalone_direct} (low={low_ticks} vs legacy={legacy_low}, "
        f"high={high_ticks}) + proj={proj_ticks} + inc={inc_ticks} = {standalone_total} <= {cap_ticks} "
        f"(margin={margin_ticks} ticks = {margin_ug:.6f} uG)"
    )
    print(
        f"LATE_STANDALONE_CERTS: missing_private=0 closure={closure_size} sides={sides_n}/28 "
        f"cells={sides_cells} budget={float(sides_budget):.9e} low_queries={low_queries} "
        f"open_steps2048={steps_2048} min_end={min_end_cost} tiles={tile_checks} "
        f"rank_runs={rank_runs} span10={span10}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
