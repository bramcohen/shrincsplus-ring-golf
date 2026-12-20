"""Decompose target and role fees by ordinary, repair and guard labels."""
from fractions import Fraction
from itertools import product
from math import prod
count = 0
for n in range(7):
    for xs in product(range(4), repeat=n):
        groups = [{i for i,t in enumerate(xs) if t == j} for j in range(4)]
        def fee(i):
            return Fraction(i+1, 2**(1+xs[i]))
        full = prod(map(fee,range(n)))*Fraction(1,2**10)
        factored = prod(prod(map(fee,g)) for g in groups)*Fraction(1,2**8)*Fraction(1,4)
        assert full == factored
        count += 1
print(count, "factored shape charges")
