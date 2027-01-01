"""Falsifying and margin checks for census 6.2.2.10-13 (InteriorJointFourClosure2752.md).

Verifies on the checked-in 9,704-band selected interior schedule:
1. All 9 zero-book bands (x.x == 0) evaluate to exact matrix value y == 0;
2. Across the 12 smallest-tick (u, q) pairs (616 bands, including sub-tick u=64, q=4),
   every pair satisfies BookTests (257 * sum(y) <= 256 * sum(x)) and every nonzero band
   satisfies 257 * y <= 256 * x (worst band ratio 0.945357, +5.464% margin after 257/256;
   u=64, q=4 exact integer margin 256*X - 257*Y = 3912409334787857452505998411);
3. Exact integer crossed local-row checks (6.2.2.13) across 5 extreme adversarial bands
   (tightest triple u=64,q=4,j=27; zero-book u=16,q=4,j=1; false-converse blend u=16,q=5,j=1;
   width-16 block-0 extra=2 max-load triple u=16,q=28,j=5; 2-block carried forced-day
   u=32,q=28,j=7,e=2), confirming 0 violations across 45,150 inequalities and recording
   160 unchanged and 32 forced-day exact-zero core ties.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import Uniform2754WorkerThreeInteriorCheap as C  # noqa: E402

F, W, R = C.F, C.W, C.R


@cache
def _profiles(book: int, support: int, d: int):
    return tuple(W.coefficients(book, support, d))


@cache
def _field(book: int, support: int, d: int, m: int, c: int, h: int):
    return W.pack([v[m][c][h] for v in _profiles(book, support, d)])


@cache
def _raw_law(q: int, book: int, sites: tuple[int, ...], force: int, hi: int, lo: int):
    n = W.sizes(book)[0]
    support = sum(1 << i for i, v in enumerate(sites) if v)
    top = n * (16 * n) ** q * (2 * F.B) ** q * factorial(q)
    bycell: dict[tuple[int, int, int], list[int]] = defaultdict(lambda: [0] * 16)
    for c in range(min(q, W.sizes(book)[1]) + 1):
        for m, terms in enumerate(R.weights(sites, c, force)):
            size = c + m + int(force >= 0)
            if size > q:
                break
            for d, j, weight in terms:
                if not weight:
                    continue
                den = n * (16 * n) ** size * (2 * F.B) ** j * factorial(j)
                assert top % den == 0
                mul = (top // den) * weight
                for h in range(max(0, size - hi), min(size, W.sizes(book)[2]) + 1):
                    tag = int(not lo or size - h > lo)
                    fields = _field(book, support, d, j, c, h)
                    row = bycell[c, h, tag]
                    for idx, x in enumerate(fields):
                        row[idx] += x * mul
    return top * R.DEN, bycell


def check_band_rows(case) -> tuple[int, int, int]:
    u, q, j, e = case.u, case.q, case.j, case.e
    prices = F.P.rates(u, q, e, j, case.triple, cover_price=F.price)
    tests = 0
    ties_unchanged = 0
    ties_forced = 0
    for b in range(11):
        book = min(2, b) if b < 8 else 3
        k, l = F.limits(book)
        hi = F.J.cap(u, b, e)
        lo = F.J.cap(u, b, case.previous) if case.previous else 0
        rel = min(4, max(-1, j - 4 * b))
        quiet = None if b >= 9 else (1 << rel if 0 <= rel < 4 else 0)
        flags = range(1 << min(b, 3)) if b <= 9 else (0, 2, 4, 6)
        for f in flags:
            sites = tuple(prices.arrivals[f >> 1][4 * b : 4 * b + 4])
            slots = tuple(x[f] for x in prices.slots[4 * b : 4 * b + 4])
            modes = [(-1, 0)]
            for i in range(4):
                if j < 4 * b + i <= j + (2 if case.triple else 6):
                    modes.append((-1, 1 << i))
                    if sites[i]:
                        modes.append((i, 0))
            for force, free in modes:
                op = F.matrix(book, sites, hi, lo, slots, rel, b >= 9, force, free)
                budget = {
                    (c, h, tag): vs[3 * tag : 3 * tag + 3]
                    for c, row in enumerate(op)
                    for h, *vs in row
                    for tag in range(2)
                }
                denom, law = _raw_law(q, book, sites, force, hi, lo)
                fees = tuple(
                    tuple(s.excluding(x) if i != rel else F.COST for x in range(q + 1))
                    for i, s in enumerate(slots)
                )
                grouped: dict[tuple[int, int, int], dict[int, list[int]]] = defaultdict(
                    lambda: defaultdict(lambda: [0, 0])
                )
                for (c, h, tag), row in law.items():
                    cost = R.masks(fees, rel, c, h)
                    aa, bb = R.split(row, cost, quiet, free)
                    key = (min(c, k), min(h, l), tag)
                    v = grouped[key][c]
                    scale = 16 ** (q + max(0, h - l) - max(0, c - k))
                    v[0] += aa * scale
                    v[1] += bb * scale
                for key, cs in grouped.items():
                    a, beta, tail = budget.get(key, (0, 0, 0))
                    sx = sum(v[0] for v in cs.values())
                    sy = sum(v[1] for v in cs.values())
                    x = max(v[0] for v in cs.values())
                    y = max(v[1] for v in cs.values())
                    rhs_unit = denom * (16 ** q)
                    assert sx * F.MASS <= (a + tail) * rhs_unit
                    assert sy * F.MASS <= (beta + tail) * rhs_unit
                    assert (sx + sy) * F.MASS <= (a + beta + tail) * rhs_unit
                    for p, d in ((x, a + tail), (y, beta + tail), (x + y, a + beta + tail)):
                        tests += 1
                        lhs, rhs = p * F.MASS, d * rhs_unit
                        assert lhs <= rhs
                        if rhs > 0 and lhs == rhs:
                            if force >= 0:
                                ties_forced += 1
                            else:
                                ties_unchanged += 1
    return tests, ties_unchanged, ties_forced


def main() -> None:
    sel_map = C.selected()
    sel = list(sel_map.values())
    assert len(sel) == 9704

    zeros = [x for x in sel if x.x == 0]
    assert len(zeros) == 9

    weights = F.J.weights()
    by_pair: dict[tuple[int, int], list] = defaultdict(list)
    for x in sel:
        by_pair[x.u, x.q].append(x)
    assert len(by_pair) == 75

    pair_order = sorted(
        (
            Q(weights[u, q] * sum(x.x for x in cs), (u ** q) * C.W.ROUND),
            u,
            q,
        )
        for (u, q), cs in by_pair.items()
    )

    old_terminal = F.terminal
    F.terminal = lambda g: C.terminal(g, False)
    try:
        for x in zeros:
            prices = F.P.rates(x.u, x.q, x.e, x.j, x.triple, cover_price=F.price)
            assert F.value(x.u, x.q, x.j, x.triple, x.e, x.previous, prices, blend=C.blend) == 0

        checked_bands = 0
        worst_band_ratio = Q(0)
        u64_q4_margin = 0
        for _, u, q in pair_order[:12]:
            cs = by_pair[u, q]
            X = sum(x.x for x in cs)
            Y = 0
            for x in cs:
                prices = F.P.rates(u, q, x.e, x.j, x.triple, cover_price=F.price)
                y = F.value(u, q, x.j, x.triple, x.e, x.previous, prices, blend=C.blend)
                assert 0 <= y and 257 * y <= 256 * x.x
                Y += y
                checked_bands += 1
                if x.x:
                    r = Q(257 * y, 256 * x.x)
                    if r > worst_band_ratio:
                        worst_band_ratio = r
            assert 257 * Y <= 256 * X
            if (u, q) == (64, 4):
                u64_q4_margin = 256 * X - 257 * Y
        assert u64_q4_margin == 3912409334787857452505998411
    finally:
        F.terminal = old_terminal

    # 5 extreme adversarial bands for 6.2.2.13 local crossed-row inequalities
    adv_keys = [(1988, 4), (1836, 4), (3672, 5), (945, 28), (974, 2)]
    total_tests = 0
    total_unchanged_ties = 0
    total_forced_ties = 0
    for k in adv_keys:
        t, tu, tf = check_band_rows(sel_map[k])
        total_tests += t
        total_unchanged_ties += tu
        total_forced_ties += tf

    assert total_forced_ties >= 8
    print(
        f"BookTests check: 9/9 zero-book y=0, 12/12 smallest pairs ({checked_bands} bands) pass "
        f"257y<=256x, u64q4_256X_257Y={u64_q4_margin}, max_257y_256x={float(worst_band_ratio):.6f}"
    )
    print(
        f"LocalRows 6.2.2.13 check: {total_tests} crossed tests pass across 5 extreme bands, "
        f"exact_zero_ties_unchanged={total_unchanged_ties}, exact_zero_ties_forced={total_forced_ties}"
    )


if __name__ == "__main__":
    main()
