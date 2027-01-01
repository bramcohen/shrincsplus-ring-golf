"""Exhaustive coordinate and finite-set checks for ReaderCoordinates2752."""
from itertools import combinations, product
from math import isqrt


def pair(i):
    r = isqrt(i)
    j = i - r*r
    return (r, j) if j < r else (j - r, r)


def line(side, fixed, varying):
    return (fixed, varying) if side else (varying, fixed)


for upper, recorded, linked in product([False, True], repeat=3):
    new = upper or (linked and not recorded)
    assert (new and recorded) == (upper and recorded)
    assert (new and not upper) == (linked and not recorded and not upper)

count = [0, 0]
overlap = 0
for n, limits in [(25, (5, 5)), (17, (5, 4)), (15, (4, 4))]:
    for half in range(2):
        for i, j in combinations(range(n), 2):
            a, b = pair(i), pair(j)
            side = int(a[0] == b[0])
            count[side] += 1
            chosen = {(half, side, p[side]) for p in (a, b)}
            other = {(half, 1-side, p[1-side]) for p in (a, b)}
            assert len(chosen) == 2 and chosen.isdisjoint(other)
            overlap += len(other) == 1
            for p in (a, b):
                assert all(0 <= p[k] < limits[k] for k in range(2))
                assert line(side, p[1-side], p[side]) == p
assert sum(count) == 1082
print("Membership cases 8, left/right selections", count, "shared opposite cell", overlap)
