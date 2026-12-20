"""Charge exactly the chosen guard tails, summing the rest freely."""
from fractions import Fraction
from itertools import product

count = 0
for n in range(6):
    for guard in product(range(2), repeat=n):
        choices = [[i%4] if g else range(4) for i, g in enumerate(guard)]
        permitted = sum(1 for _ in product(*choices))
        assert Fraction(permitted, 4**n) == Fraction(1, 4**sum(guard))
        count += permitted
print(count, "guard tail choices")
