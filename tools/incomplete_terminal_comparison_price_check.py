"""Separate comparison probabilities from prices on named helper sets."""
from fractions import Fraction
from itertools import product
from math import prod
count = 0
for n in range(6):
    for xs in product(range(3), repeat=n):
        k = {i for i,v in enumerate(xs) if v == 0}
        a = {i for i,v in enumerate(xs) if v == 1}
        comp = [Fraction(i,8) for i in range(n)]
        bits = [Fraction(1,2**(i%5)) for i in range(n)]
        entry = [Fraction(i+3,7) for i in range(n)]
        weight = prod(comp[i]*bits[i] for i in k|a)*prod(entry[i] for i in a)
        local = prod(bits[i] for i in k)*prod(entry[i]*bits[i] for i in a)
        assert weight == local*prod(comp[i] for i in k|a)
        count += 1
print(count, "comparison price products")
