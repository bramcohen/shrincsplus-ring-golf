"""Test widening the outline catalog for nonnegative prices."""
from fractions import Fraction as F
from itertools import combinations

count = 0
for n in range(9):
    catalog = list(range(n))
    for r in range(n+1):
        for represented in combinations(catalog, r):
            for degree in range(3):
                def allowance(o):
                    return F(1+o+degree, 64)
                assert sum(map(allowance, represented)) <= sum(map(allowance, catalog))
                count += 1
print(count, "outline cover comparisons checked")
