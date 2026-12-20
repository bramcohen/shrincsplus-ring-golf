"""Only the empty return set contributes to the distinct-helper degree sum."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(8):
    route = list(range(n))
    subsets = [s for k in range(3) for s in combinations(route,k)]
    for m in range(3):
        for e in range(n+2):
            coeff = sum(prod(F(i+1,256) for i in route if i not in kept)
                        for kept in combinations(route,e))
            for c in range(5):
                amount = sum(coeff for s in subsets if len(set(route)-set(s)) == n
                             and n-e <= c and all(z >= m for z in route))
                assert amount <= (coeff if all(z >= m for z in route) else 0)
                count += 1
print(count, "single-use degree checks")
