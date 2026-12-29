"""Replay Frozen with rounded first-site rates on the nontriple branch.

Add --simple to use the uniform offsets. Add --endpoint-only to
use only the upper endpoints. --check-grid compares both short tables
with the complete interval maxima, independently of any plan.
"""
import argparse
from bisect import bisect_left
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

import Uniform2752InteriorFrozen as frozen

S = frozen.F.J.S
original = S.sieve


def endpoints(q, simple):
    """The last bucket includes 2*q+4. Other entries are offsets from q."""
    assert 4 <= q <= 28
    last = 2 * q + 4
    if simple:
        offsets = (3, 4, 5, 6, 7, 9, 12)
    elif q <= 7:
        offsets = ()
    elif q == 8:
        offsets = (8, 11)
    elif q == 9:
        offsets = (7, 9, 12)
    elif q == 10:
        offsets = (6, 7, 12)
    elif q == 11:
        offsets = (5, 6, 7, 10)
    elif q <= 13:
        offsets = (4, 5, 6, 7, 9, q + 1)
    elif q == 14:
        offsets = (3, 4, 5, 6, 7, 10, 16)
    elif q == 15:
        offsets = (3, 4, 5, 6, 7, 9, 10, 17)
    elif q == 16:
        offsets = (3, 4, 5, 6, 7, 9, 12)
    elif q <= 18:
        offsets = (*range(2, 10), 12)
    elif q in (19, 23):
        offsets = (*range(1, 11), 12)
    elif q in (20, 21):
        offsets = (*range(1, 11), 32 - q, q + 1)
    elif q <= 25:
        offsets = (*range(1, 8), 9, 10, 11, 16)
    elif q <= 27:
        offsets = (*range(2, 8), 9, 10, 11, 16, q + 3)
    else:
        offsets = (*range(2, 8), 9, 11, 16, 31)
    return tuple(q + x for x in offsets if q + x < last) + (last,)


# An endpoint suffices for the bound with its own marker choice.
# Include these extra entries to reproduce the more conservative
# componentwise maximum of the original independently chosen bounds.
EXTRA = {
    True: {13: (23,), 14: (22,), 18: (20,), 25: (27,), 28: (30, 38)},
    False: {14: (22,), 20: (20,), 22: (22,), 24: (39,), 26: (27,),
            27: (55,), 28: (38, 43)},
}


def maximum(rows):
    return tuple(tuple(map(max, zip(*part, strict=True))) for part in zip(*rows, strict=True))


@cache
def table(q, simple, endpoint_only):
    start = 0
    result = []
    for end in endpoints(q, simple):
        extra = () if endpoint_only else EXTRA[simple].get(q, ())
        samples = [original(q, end)] + [original(q, r) for r in extra if start <= r < end]
        result.extend([maximum(samples)] * (end + 1 - start))
        start = end + 1
    return tuple(result)


def check():
    for simple in (True, False):
        count = 0
        for q in range(4, 29):
            grid = endpoints(q, simple)
            assert tuple(sorted(set(grid))) == grid
            count += len(grid)
            rows = table(q, simple, False)
            fast = table(q, simple, True)
            for r in range(2 * q + 5):
                i = bisect_left(grid, r)
                assert fast[r] == original(q, grid[i])
            lo = 0
            for hi in grid:
                expected = maximum([original(q, r) for r in range(lo, hi + 1)])
                assert all(rows[r] == expected for r in range(lo, hi + 1)), (q, lo, hi)
                lo = hi + 1
        assert count == (193 if simple else 200)
        print("simple" if simple else "tuned", count, "endpoints,",
              count + sum(map(len, EXTRA[simple].values())), "including extras")


def main():
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--simple", action="store_true")
    parser.add_argument("--endpoint-only", action="store_true")
    parser.add_argument("--check-grid", action="store_true")
    parser.add_argument("--build-grid", action="store_true")
    args, rest = parser.parse_known_args()
    if args.check_grid:
        check()
        return

    simple = args.simple
    if args.build_grid:
        count = 0
        for q in range(4, 29):
            rows = table(q, simple, args.endpoint_only)
            lo = 0
            for hi in endpoints(q, simple):
                print(q, lo, hi, *[x for line in rows[hi] for x in line])
                lo = hi + 1
                count += 1
        print(count, "intervals,", original.cache_info().misses, "sieve evaluations",
              file=sys.stderr)
        return

    def rounded(q, r):
        assert 0 <= r <= 2 * q + 4
        return table(q, simple, args.endpoint_only)[r]

    S.sieve = rounded
    sys.argv[1:] = rest
    frozen.main()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
