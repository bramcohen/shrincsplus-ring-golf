"""Check coverage by union over a fixed finite menu with arbitrary overlaps."""
from fractions import Fraction
from itertools import product

count = 0
for rows in product(range(8), repeat=4):
    covered = sum(Fraction(bool(x), 2**j) for j, x in enumerate(rows))
    charge = sum(Fraction((x >> i) & 1, 2**j) for i in range(3) for j, x in enumerate(rows))
    assert covered <= charge
    count += 1
print(count, "overlap patterns checked")
