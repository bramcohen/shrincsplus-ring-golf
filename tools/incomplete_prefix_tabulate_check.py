"""Test indexing finite stopped rows with unequal family sizes."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for sizes in product(range(4), repeat=4):
    rows = [(x, z) for x, n in enumerate(sizes) for z in range(n)]
    def cost(x, z):
        return F(x+1, 16)*prod(F(i+1, 2048) for i in range(z))
    for frame in range(2):
        flat = sum(cost(*rows[i]) for i in range(len(rows)) if rows[i][0]%2 == frame)
        nested = sum(cost(x, z) for x, n in enumerate(sizes) if x%2 == frame for z in range(n))
        assert flat == nested
        count += 1
print(count, "finite ledger indexing comparisons checked")
