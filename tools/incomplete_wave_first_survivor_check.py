"""Recompose the charge for a live first run and a family of distinct tails."""
from fractions import Fraction
from itertools import combinations

count = 0
for i in range(4):
    first = Fraction(1, 2**(4-i))
    for n in range(9):
        for fixed in combinations(range(8), n):
            tail = Fraction(len(fixed), 1 << 14)
            assert first*tail == Fraction(len(fixed)*(1 << i), 1 << 18)
            count += 1
print(count, "first-word continuations checked")
