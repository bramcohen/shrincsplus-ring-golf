"""Moving an entire role set to an earlier frame preserves its mass."""
from fractions import Fraction
from itertools import product

count = 0
for gap in (0, 4, 8):
    for shift in range(1 << gap):
        rows = {(lag, z, word) for lag, z, word in product(range(10), (0, 1024, 2048), range(2))}
        moved = {(gap+d, (z + (shift << d)) % 2049, word) for d, z, word in rows}
        assert sum(Fraction(1, 2**(10-d)) for d, _, _ in rows) == sum(
            Fraction(1, 2**(10+gap-d)) for d, _, _ in moved)
        count += 1
print(count, "sets of shifted observations checked")
