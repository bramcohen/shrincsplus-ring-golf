"""Distribute a fixed run price over target comparisons on active labels."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(5):
    for xs in product(range(4), repeat=n):
        for mask in product(range(3), repeat=n):
            active = [i for i, v in enumerate(xs) if v]
            def compare(j, i):
                return Fraction(1+(j+mask[i])%3,6)
            def cost(i):
                return Fraction(i+1,2**xs[i])
            price = sum(Fraction(j+1,6)*prod(compare(j,i) for i in active) for j in range(3))
            bill = sum(Fraction(j+1,6)*prod(compare(j,i)*cost(i) for i in active) for j in range(3))
            assert price*prod(cost(i) for i in active) == bill
            count += 1
print(count, "averaged run bills")
