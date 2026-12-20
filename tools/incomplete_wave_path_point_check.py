"""Reassociate a whole path by label, including labels absent from a leg."""
from itertools import product
from fractions import Fraction
from math import prod

count = 0
for cut in [28, 32]:
    for row in product(range(1, 8 if cut == 28 else 4), repeat=4):
        factors = [[Fraction(1, 2**(j + d + 1)) if tag >> d & 1 else 1
                    for d in range(3)] for j, tag in enumerate(row)]
        assert prod(map(prod, factors)) == prod(map(prod, zip(*factors)))
        count += 1
print(count, "path products checked")
