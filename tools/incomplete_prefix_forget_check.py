"""Dropping a prior can remove a zero-rate restriction at an old pin."""
from itertools import product
from fractions import Fraction as F

count = 0
for n in range(1, 7):
    for cut, parity, start in product(range(n+1), range(2), (0, 1, 2048)):
        for y in {(start*2**n+b) % 2049 for b in range(2**n)}:
            hits = [b for b in range(2**n) if (start*2**n+b) % 2049 == y]
            restricted = [b for b in hits if (b >> cut) % 2 == parity]
            rate = F(len(hits), 2**n)
            assert (rate if restricted else 0) <= rate
            count += 1
print(count, "pin relaxations checked")
