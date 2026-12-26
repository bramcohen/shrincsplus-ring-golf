"""Positive sums over ordered alternate witnesses for one and two active days."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeTwoDays import (
    C0, C1, D0, D1, F, H0, H1, PROFILES as OLD, add, book, physical_row, profiles,
)
from Uniform2754WorkerThreeRelease import words

DAYS = ((D0, C0, H0), (D1, C1, H1))
DIRECT = D0 | D1
PROFILES = ((64, 34, 34), (0, 64, 34), (0, 0, 64))
DEN = 1 << 16


def check_profiles():
    profiles()
    for row, earlier in zip(PROFILES, OLD, strict=True):
        assert all(x >= 8 * y for x, y in zip(row, earlier))
    for column in zip(*PROFILES):
        assert Q(sum(x * w for x, w in zip(column, (72, 34, 22))), 64 * 128) >= Q(5, 9)
    # All three specified-site bounds at the two-day onset fit the first row.
    assert all(Q(x, DEN) >= Q(1, 1984) for x in PROFILES[0])


def four_owner_gap():
    # The target always takes zero. A departure at date zero puts the
    # owner at offset one on date one, with ten fair bits to date eleven.
    sites = {1}
    for _ in range(10):
        assert not sites.intersection({0, 1024, 1025})
        sites = {(2 * x + u) % 2049 for x in sites for u in (0, 1)}
    assert sites == set(range(1024, 2048))
    assert {1025, 1026} <= sites
    assert len({w[2] for w in words(2)}) > 1
    a = Q(1, 1024)
    enter = 3 * a / 4 - a * a / 4
    hit = 5 * a / 4 - a * a / 2
    cold = 3 * a * a
    no_hit_center = (1 - hit)**4 - (1 - hit - enter)**4
    abstract = 1 - (1 - enter)**4 - (1 - cold) * no_hit_center + cold / 4
    return 12 * a * a - abstract


def extend(table, row):
    out = Counter()
    for (mask, centers), weight in table.items():
        for bits, extra, mass in row:
            base = mask | (bits & DIRECT)
            flags = bits & ~DIRECT
            assert flags.bit_count() <= 1
            out[base, centers + extra] += weight * mass
            if flags and not mask & flags:
                out[base | flags, centers + extra] += weight * mass
    return out


def accepted(mask, need, days):
    for direct, cold, hot in DAYS[:days]:
        if mask & (cold | hot):
            if mask & (cold | hot) != cold | hot or not need & direct:
                return False
        elif need & direct and not mask & direct:
            return False
    return True


def payouts(table, need, days, weighted=False):
    last_hot = DAYS[days - 1][2]
    out = Counter()
    for (mask, centers), weight in table.items():
        if accepted(mask, need, days):
            if weighted:
                count = (mask & (H0 | H1)).bit_count()
                weight *= 17**count * 16**(days - count)
            out[centers + bool(mask & last_hot)] += weight
    return out


def explicit(rows, need, weighted=False):
    # Independent reference. Form the actual product of counts on each outcome.
    out = Counter()
    for outcome in product(*rows):
        count = sum(x[1] for x in outcome)
        plain = 1
        for _, _, mass in outcome:
            plain *= mass
        for direct, cold, hot in DAYS:
            if not need & direct:
                plain *= 16 if weighted else 1
                continue
            d = any(x[0] & direct for x in outcome)
            pairs = sum(bool(x[0] & cold) for x in outcome) * sum(bool(x[0] & hot) for x in outcome)
            if weighted:
                d *= 16
                pairs *= 17
            if direct == D1:
                out[count + 1] += plain * pairs
                plain *= d
            else:
                plain *= d + pairs
        out[count] += plain
    return out


def audit(rows, weighted=False):
    checks = 0
    for indices in product(range(3), repeat=3):
        owners = [rows[i] for i in indices]
        left = {(0, 0): 1}
        for row in owners:
            left = extend(left, row)
        for need in range(4):
            assert payouts(left, need, 2, weighted) == explicit(owners, need, weighted)
            checks += 1
    return checks


def margins(left, right, days, den, n, need, weighted=False):
    unit = 2048**days
    g = gcd(unit, den)
    a, b = (unit // g)**n, (den // g)**n
    if weighted:
        b *= 16**days
    warm = n * (n - 1)
    margin = [0] * (n + 3)
    for (mask, e), weight in right.items():
        x = 4 * warm if need & D0 and not mask & D0 else F
        y = 4 * warm if need & D1 and not mask & D1 else F
        margin[e] += b * weight * x * y
        margin[e + 2] += b * weight * warm * ((y if need & D0 else 0) + (x if need & D1 else 0))
    for e, v in payouts(left, need, days, weighted).items():
        assert e <= n
        margin[e] -= v * a * F * F
    for j in range(n + 1, -1, -1):
        margin[j] += margin[j + 1]
    return margin


def one_day(weighted=False):
    row = [(0, 0, 3833), (D0, 0, 2), (C0, 0, 2), (H0, 0, 2), (0, 1, 1)]
    abstract = [(0, 0, 2045), (D0, 0, 2), (0, 1, 1)]
    left = right = {(0, 0): 1}
    cases = 0
    for n in range(30):
        for need in range(2):
            assert min(margins(left, right, 1, 3840, n, need, weighted)) >= 0
            cases += n + 1
        left = extend(left, row)
        right = add(right, abstract)
    return cases


def weighted_onset(flip):
    rows = [physical_row(*p, DEN, flip) for p in PROFILES]
    assert audit(rows, weighted=True) == 108
    left = right = {(0, 0): 1}
    cases = 0
    for n in range(30):
        for need in range(4):
            assert min(margins(left, right, 2, DEN, n, need, weighted=True)) >= 0
            cases += n + 1
        left = extend(left, rows[0])
        right = add(right, book(0))
    assert cases == 1860
    return cases


def compare(counts, left, right, stats):
    n = sum(counts)
    scale = (2048**2 // DEN)**n
    base = sum(v for (m, _), v in left.items() if not m & ~DIRECT)
    assert base * scale == sum(right.values())
    for need in range(4):
        margin = margins(left, right, 2, DEN, n, need)
        stats["thresholds"] += n + 1
        if min(margin) < 0:
            assert counts == (0, 0, n) and need == D1 and n >= 2
            assert margin[0] >= 0 and margin[1] < 0 and min(margin[2:]) >= 0
            assert margin[0] + 2047 * margin[1] >= 0
            stats["jump"] += 1
            stats["limit"] = min(stats["limit"], 1 + margin[0] // -margin[1])
            if n == 4:
                gap = Q(-margin[1], F**2 * 2048**(2*n))
                assert payouts(left, need, 2)[1] == n * (n - 1) * DEN**n // 1024**2
                stats["gap"] = gap
        if counts == (n, 0, 0):
            stats["onset"] += n + 1
            assert min(margin) >= 0


def visit(rows, counts, left, right, stats):
    i = len(counts)
    if i == len(rows):
        compare(counts, left, right, stats)
        return
    for k in range(30 - sum(counts)):
        if k:
            left = extend(left, rows[i])
            right = add(right, book(i))
        visit(rows, counts + (k,), left, right, stats)


def two_days(flip):
    rows = [physical_row(*p, DEN, flip) for p in PROFILES]
    assert audit(rows) == 108
    stats = Counter(limit=10**9)
    visit(rows, (), {(0, 0): 1}, {(0, 0): 1}, stats)
    assert stats["thresholds"] == 451360 and stats["onset"] == 1860
    assert stats["jump"] == 28 and stats["limit"] == 2221
    assert stats["gap"] == four_owner_gap() > 0
    print("change" if flip else "repeat", stats["thresholds"], "onset", stats["onset"],
          "combined", stats["jump"], "ratio", stats["limit"], "four-owner gap", stats["gap"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weighted-onset", action="store_true", help="factor 17/16 on each active pair")
    args = parser.parse_args()
    check_profiles()
    print("one day", one_day(args.weighted_onset), flush=True)
    for change in (False, True):
        if args.weighted_onset:
            print("weighted onset", "change" if change else "repeat", weighted_onset(change))
        else:
            two_days(change)
