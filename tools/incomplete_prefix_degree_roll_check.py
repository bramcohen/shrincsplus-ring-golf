"""Test old-label reuse with a falling fresh price at each degree."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


def rate(i, z):
    return F(1+i+z, 128) if i < d else F(1, 2048)


def reuse(ys, count):
    if not ys:
        return F(prod(max(q-d-i, 0) for i in range(count)), 2048**count)
    same = reuse(ys[1:], count)
    return same if not count else same+sum(rate(ys[0], z) for z in sites)*reuse(ys[1:], count-1)


count = 0
for q in range(1, 6):
    for d in range(q+1):
        for r in range(6):
            sites = range(r)
            bill = sum(prod(rate(i, z) for z, i in enumerate(xs))
                       for xs in permutations(range(q), r))
            assert bill <= reuse(list(range(d)), r)
            count += 1
print(count, "degree reuse comparisons checked")
