"""Check an overlapping cover against a sum of local stage bills."""
from fractions import Fraction
from itertools import product

count = 0
for n in range(6):
    for xs in product(range(1, 8), repeat=n):
        weights = [Fraction(x, 8) for x in xs]
        bills = [sum(w for w, x in zip(weights, xs) if x & (1 << i)) for i in range(3)]
        assert sum(weights) <= sum(bills)
        count += 1
print(count, "overlapping stage covers")
