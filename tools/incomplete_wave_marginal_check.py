"""Check the helper product bound on every subset of a small shape space."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(4):
    rows = list(product((1, 3), repeat=n))
    for mask in range(1 << len(rows)):
        family = [r for i, r in enumerate(rows) if mask >> i & 1]
        mass = sum(Fraction(1, 2**sum(r)) for r in family)
        bound = prod(sum(Fraction(1, 2**d) for d in {r[j] for r in family})
                     for j in range(n))
        assert mass <= bound
        count += 1
print(count, "families checked")
