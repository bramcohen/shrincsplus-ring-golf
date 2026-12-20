"""Check the sum bound for disjoint observations with common layout prices."""
from fractions import Fraction as F
from itertools import product

count = 0
for masses in product((0, F(1, 9), F(1, 4)), repeat=4):
    for prices in product((0, F(1, 7), 1), repeat=4):
        paid = sum(m*p for m, p in zip(masses, prices))
        cap = sum(sum(masses[i:i+2])*max(prices[i:i+2]) for i in (0, 2))
        assert paid <= cap
        count += 1
print(count, "grouped charge comparisons checked")
