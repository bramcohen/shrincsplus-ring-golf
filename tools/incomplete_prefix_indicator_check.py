"""Check the weighted subset expansion including the empty subset."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
base = Fraction(9, 8)
for pieces in product(range(1, 5), repeat=4):
    scale = 1/base**sum(pieces)
    total = sum(prod(base**a-1 for a, b in zip(pieces, subset) if b)
                for subset in product((0, 1), repeat=4))
    assert scale*total == 1
    count += 1
print(count, "weighted subset expansions checked")
