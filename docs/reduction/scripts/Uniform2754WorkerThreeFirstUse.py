"""First-use bounds for the aligned width-16 cut at 12. See WorkerThreeFirstUse."""

import argparse
import importlib.util
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, perm
from pathlib import Path
from unittest.mock import patch


MOD = 2049
PEAK = Q(1, 2048)
TICKS = 1 << 32
ROLES = ((1026, 0), (1028, 1), (1027, 1), (2, 1), (4, 2))
SHAPES = ((0, 2, 4), (1, 2, 3), (1, 2, 4))


def overlaps(x, size, y, width):
    return (y - x) % MOD < size or (x - y) % MOD < width


def destinations(y, h, first):
    yield y + 1024, 2
    for date in range(max(first, h - 9), h):
        n = 1 << (h - date - 1)
        top = y - y % (2 * n)
        if y & n:
            yield top + 1024, n // 2 + 1
        else:
            yield top + 2 * n - 1 - 1024 - n // 2, n // 2 + 1


@cache
def hits(y, h, first):
    sites = tuple(destinations(y, h, first))
    prices = []
    for position, lag in ROLES:
        width = 1 << (h - lag)
        possible = any(overlaps(position * width, width, lo, count) for lo, count in sites)
        prices.append(2048 // width if possible else 0)
    return tuple(prices)


def profile(target):
    def lane(first):
        caps = [hits(target >> (12 - h), h, first) for h in range(first + 4, 13)]
        return tuple(max(1, *values) for values in zip(*caps))
    return lane(0), lane(4), lane(8)


def named():
    histogram = Counter(profile(y) for y in range(4096))
    assert sorted(histogram.values()) == [16, 16, 240, 240, 256, 768, 768, 768, 1024]
    result = Counter()
    for (b, c, d), count in histogram.items():
        for far, middle, near in SHAPES:
            idle = ROLES[near][0] // 2
            poly = Counter({(0, 0, 0): Q(count * idle, 4096)})
            for r in (far, middle, near):
                for (i, j, k), v in list(poly.items()):
                    poly[i + 1, j, k] += v * b[r] * PEAK
                    poly[i, j + 1, k] += v * c[r] * PEAK
                    poly[i, j, k + 1] += v * d[r] * PEAK
            result.update(poly)
    assert len(result) == 20 and result[0, 0, 0] == 5
    assert (result[1, 0, 0], result[0, 1, 0], result[0, 0, 1]) == (
        Q(77, 2048), Q(107, 4096), Q(545, 65536))
    return result


def check_sites():
    # Build the same sets by following children and visiting individual offsets.
    count = 0
    reachable = [{p} for p, _ in ROLES]
    for h in range(1, 13):
        for r, (_, lag) in enumerate(ROLES):
            if h > lag:
                reachable[r] = {(2 * x + b) % MOD for x in reachable[r] for b in (0, 1)}
        for first in (0, 4, 8):
            if h < first + 4:
                continue
            for y in range(1 << h):
                sites = {(y - 1024) % MOD, (y + 1024) % MOD}
                for age in range(min(9, h - first)):
                    origin = (y >> age) ^ 1
                    for x in range((1 << age) // 2 + 1):
                        z = 1024 + x
                        if origin & 1:
                            z = (1 << age) - 1 - z
                        sites.add(((origin << age) + z) % MOD)
                assert sites == {(lo + x) % MOD for lo, length in destinations(y, h, first)
                                 for x in range(length)}
                for r, (_, lag) in enumerate(ROLES):
                    want = 2048 >> (h - lag) if not sites.isdisjoint(reachable[r]) else 0
                    assert hits(y, h, first)[r] == want
                    count += 1
    print("first-site comparisons", count)


def check_caps():
    for t in (12, 13):
        counts = Counter(x % MOD for x in range(1 << t))
        assert max(counts.values()) * PEAK.denominator == 1 << t
    for gap in range(11, 45):
        width = 1 << gap
        assert Q(ceil(Q(width, MOD)), width) <= PEAK
    print("owner and gap bounds checked")


def opening(j11, i, matrices):
    def marker(t):
        assert t == 12
        return PEAK

    with patch.object(j11.U, "prim", marker):
        return j11.prefix(i, matrices)


def fees(pairs, sharpen):
    extra = sum(pairs.prim(t) for t in range(7, 12))
    assert extra == Q(5, 1920)
    outer_d = PEAK if sharpen else Q(1, 512)
    unused = (PEAK + extra / 512,) * 3 + (PEAK + extra * outer_d,)
    first = tuple(Q(x, 1 << 20) for x in (2054, 518, 518, 514 if sharpen else 518))
    return ((1, 1, Q(1, 4), Q(1, 4)), (0, 1, 1, Q(1, 4)), unused, first)


def price(j11, i, end, tables, names, sharpen=False):
    pairs, mesh = j11.U, j11.S
    prices = fees(pairs, sharpen)

    @cache
    def finish(k, a, b, c, d):
        total = 0
        for (l, y, z), v in names.items():
            key = k, a, b + l, c + y, d + z
            ways = factorial(a) * factorial(b + l) * factorial(c + y) * factorial(d + z)
            total += v * ways * tables[l].get(key, 0)
        return ceil(total * mesh)

    @cache
    def close(k, h, g, u, x, a=0, b=0, c=0, d=0):
        if not h + g + u + x:
            return finish(k, a, b, c, d)
        if h:
            cohort, rest = 0, (k, h - 1, g, u, x)
        elif g:
            cohort, rest = 1, (k, h, g - 1, u, x)
        elif u:
            cohort, rest = 2, (k, 0, 0, u - 1, x)
        else:
            cohort, rest = 3, (k, 0, 0, 0, x - 1)
        total = close(*rest, a, b, c, d) if cohort >= 2 else 0
        lanes = ((a + 1, b, c, d), (a, b + 1, c, d), (a, b, c + 1, d), (a, b, c, d + 1))
        for rate, next_counts in zip(prices[cohort], lanes):
            if rate:
                total += rate * close(*rest, *next_counts)
        return ceil(total)

    amount = sum(v * close(*key) for key, v in end.items())
    rows = pairs.P.rows
    scale = rows.weight(i, 0) * rows.unit_cap(0) * perm(i + 4, 3)
    close.cache_clear()
    finish.cache_clear()
    return scale * Q(amount, mesh * mesh)


def report(j11, i, matrices, tables, names):
    rows = j11.U.P.rows
    booked = rows.read_interior(rows.WORD[i], 11, 0)
    end = opening(j11, i, matrices)
    safe, sharp = (ceil(TICKS * price(j11, i, end, tables, names, mode))
                   for mode in (False, True))
    assert 0 < sharp <= safe
    if i == 10:
        assert (booked, safe, sharp) == (18926755840, 18370352733, 18138091452)
    print(i, booked, safe, sharp, booked - safe, booked - sharp, flush=True)


def replay(indices, names):
    file = Path(__file__).with_name("three_grid_j11.py")
    spec = importlib.util.spec_from_file_location("j11", file)
    j11 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(j11)
    assert j11.S == 1 << 240
    assert tuple(j11.U.P.shapes.near(s) for s in range(3)) == (1, 0, 1)
    matrices = j11.matrices()
    print("row booked conservative refined slack_conservative slack_refined", flush=True)
    for i in indices:
        report(j11, i, matrices, j11.tables(i), names)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    runs = parser.add_mutually_exclusive_group()
    runs.add_argument("--pilot", action="store_true", help="replay row 10")
    runs.add_argument("--rows", nargs="+", type=int, choices=range(11), help="replay these rows")
    args = parser.parse_args()
    check_caps()
    check_sites()
    coefficients = named()
    print("4096 targets, 9 joint profiles, 20 coefficients", flush=True)
    if args.pilot or args.rows:
        replay([10] if args.pilot else args.rows, coefficients)
