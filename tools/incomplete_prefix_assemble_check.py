"""Check primary coverage after summing a family over distinct layouts."""
from itertools import product
from fractions import Fraction as F

count = 0
for weights in product((0, F(1, 3), F(2, 3), 1), repeat=3):
    for paid in product(range(2), repeat=3):
        if sum(x*y for x, y in zip(weights, paid)) < 1:
            continue
        for selected in range(4):
            families = [tuple(y if i == selected else 0 for y in paid) for i in range(4)]
            assert sum(sum(x*y for x, y in zip(weights, family)) for family in families) >= 1
            count += 1
print(count, "weighted layout covers checked")
