"""Combine the fixed guard and repair charges with ordinary suffix mass."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(6):
    for xs in product(range(4), repeat=n):
        center = [i for i,a in enumerate(xs) if a==0]
        fresh = [i for i,a in enumerate(xs) if a==1]
        fees = [Fraction(i+1,7) for i in range(n)]
        total = prod(Fraction(1,4) if i in center else fees[i] for i in center+fresh)
        assert total == Fraction(1,4**len(center))*prod(fees[i] for i in fresh)
        count += 1
print(count, "guard charges")
