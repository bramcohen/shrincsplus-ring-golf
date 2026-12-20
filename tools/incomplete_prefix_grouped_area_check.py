"""Test the subset expansion after grouping by layout."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

count = 0
for rates in product((0, F(1, 3), 1), repeat=4):
    for n in range(5):
        value = cap = 0
        for size in range(n+1):
            for s in combinations(range(n), size):
                coeff = prod(F(x+1, 7) for x in s)
                value += sum(coeff*p**size for p in rates)
                cap += 4*coeff*max(rates)**size
        assert value <= cap
        count += 1
print(count, "grouped area comparisons checked")
