"""Transfer primary weights to the run and licensed-set predicates."""
from fractions import Fraction as F
from itertools import product

count = 0
for weights in product((0, F(1, 2), 1), repeat=3):
    for frames in product(range(2), repeat=3):
        for base in range(2):
            charge = sum(a for a, f in zip(weights, frames) if f == base)
            if charge < 1:
                continue
            for free in product((0, 1), repeat=3):
                assert sum(a for a, f, x in zip(weights, frames, free) if f == base or x) >= 1
                count += 1
print(count, "primary weight transfers checked")
