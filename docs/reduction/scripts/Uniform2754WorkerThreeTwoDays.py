"""Two consecutive free days. Check all histograms by positive integer convolution."""
import argparse
import sys
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import bounds, upper

PROFILES = ((8, 4, 4), (0, 8, 4), (0, 0, 8))
D0, D1, C0, H0, C1, H1 = (1 << i for i in range(6))
F = 1 << 24
LIMIT = 28


def profiles():
    # A row index j tracks the first day on which a parent can appear.
    # All other cases are covered by a convex combination and an empty row.
    for b in (0, 4, 5, 6):
        for h in range(b, 45 + b):
            x, y = bounds(h, b, 0)
            # Keep the entry denominator for all three dates. In particular
            # nothing after the cut has been deleted from the earlier log.
            first = 11 if b else 10
            den = 2**h - (2**(h - b) if b else 0)
            den -= sum(2 * upper(i) * 2**(h - i) for i in range(first, h))
            z = Q(upper(h + 2), 4 * den) if h + 2 >= first else Q(0)
            row = tuple(1024 * v for v in (x, y, z))
            if not b and 8 <= h <= 10:
                assert all(8 * v <= p for v, p in zip(row, PROFILES[10 - h]))
            else:
                assert max(row) <= Q(5, 9)
    mix = (Q(5, 9), Q(5, 18), Q(5, 36))
    assert sum(mix) <= 1
    assert all(sum(a * b for a, b in zip(mix, col)) == 8 * Q(5, 9) for col in zip(*PROFILES))


def physical(i, flip):
    return physical_row(*PROFILES[i], 8192, flip)


def physical_row(x, y, z, denominator, flip):
    # Each row has a grant mask, center count and mass in units of 1/denominator.
    # Remove a first entry that stays. This is a shared outcome in profile A.
    assert 0 <= x <= denominator and x % 4 == 0 and y % 2 == 0
    assert y >= 0 and z >= 0
    rows = [(D0, 0, x), (D1, 0, x // 4), (C0, 0, y), (C1, 0, z), (H1, 0, z)]
    if flip:
        rows.extend([(D1, 0, y), (H0, 1, y // 2), (H0, 0, y // 2)])
    else:
        rows.extend([(D1 | H0, 0, y), (0, 1, y // 2)])
    silent = denominator - x // 4 - sum(v for _, _, v in rows)
    assert silent >= 0
    return [(0, 0, silent)] + [r for r in rows if r[2]]


def book(i):
    # Weights in 2048^2 units. When i != 0 omit the possible rank hit on
    # an entry followed by a stay, retaining the exit. This lowers the book.
    rows = [(D1, 0, 1024)]
    if i != 0:
        rows.append((0, 1, 1024))
    for mask, w in ((0, 2045), (D0, 2)):
        rows.extend([(mask, 0, 2045 * w), (mask | D1, 0, 2 * w), (mask, 1, w)])
    return rows


def add(table, rows):
    out = Counter()
    for (mask, centers), weight in table.items():
        for hit, extra, v in rows:
            out[mask | hit, centers + extra] += v * weight
    return out


def covered(m):
    return ((m & 3) | (D0 if m & (C0 | H0) == C0 | H0 else 0)
            | (D1 if m & (C1 | H1) == C1 | H1 else 0))


def compare(counts, left, right, flip, carry=False):
    n = sum(counts)
    scale = F * F * 512**n
    assert sum(right.values()) == sum(left.values()) * 512**n
    for need in range(4):
        # If both days were required and only the last remains, a shared
        # path was removed. For q>=4 the same lower fee always applies.
        fee_load = n + int(carry and need == D1 and n in (2, 3))
        warm = fee_load * (fee_load - 1)
        cold = 4 * warm
        margin = [0] * (n + 1)
        for (m, e), v in right.items():
            first = cold if need & D0 and not m & D0 else F
            second = cold if need & D1 and not m & D1 else F
            margin[e] += v * first * second
            shifted = min(n, e + 2) if carry else e
            if need & D0:
                margin[shifted] += v * warm * second
            if need & D1:
                margin[shifted] += v * warm * first
        for (m, e), v in left.items():
            if covered(m) & need == need:
                pair = carry and m & (C1 | H1) == C1 | H1
                margin[e + int(pair)] -= v * scale
        running = 0
        for k in range(n, -1, -1):
            running += margin[k]
            assert running >= 0, (counts, flip, need, k)
    return 4 * (n + 1)


def visit(counts, left, right, flip, extra=False, carry=False):
    i = len(counts)
    if i == len(PROFILES):
        if extra and sum(counts) != LIMIT + 1:
            return 0
        return compare(counts, left, right, flip, carry)
    p, u = physical(i, flip), book(i)
    tests = 0
    for count in range(LIMIT + int(extra or carry) - sum(counts) + 1):
        if count:
            left, right = add(left, p), add(right, u)
        tests += visit(counts + (count,), left, right, flip, extra, carry)
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the two-day check")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--extra-owner", action="store_true", help="only the new rows at n=29")
    mode.add_argument("--carry-pair", action="store_true", help="count a last pair as a center, n up to 29")
    args = parser.parse_args()
    profiles()
    for flip in (False, True):
        total = visit((), {(0, 0): 1}, {(0, 0): 1}, flip, args.extra_owner, args.carry_pair)
        expected = 55800 if args.extra_owner else 395560
        assert total == (451360 if args.carry_pair else expected)
        print("change" if flip else "repeat", total)
