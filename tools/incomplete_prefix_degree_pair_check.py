"""Compare a last-spot coefficient invoice with the full trail coefficient."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
count = 0
for n in range(6):
    def coeff(l,e):
        return sum(prod(F(z+1,128) for z in u) for u in combinations(l,n-e))
    for l in permutations(range(n)):
        for c in range(4):
            for e in range(n+1):
                actual = coeff(l,e) if n-e <= c else 0
                assert actual <= coeff(range(n),e)
                count += 1
print(count, "last-spot coefficient checks")
