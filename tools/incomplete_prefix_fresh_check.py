"""Bound injective sums by independent fresh-helper columns."""
from itertools import permutations
from fractions import Fraction as F
from math import prod

count = 0
for q in range(7):
    for n in range(6):
        for cut in range(q+1):
            def rate(y, z):
                return F(y+z, 17)
            fresh = range(cut, q)
            exact = sum(prod(rate(y, z) for z, y in enumerate(a))
                        for a in permutations(fresh, n))
            relaxed = prod(sum(rate(y, z) for y in fresh) for z in range(n))
            assert exact <= relaxed
            count += 1
print(count, "fresh column products checked")
