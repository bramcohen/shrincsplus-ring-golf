"""A disjoint pair splits the return set without changing the product."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for side in product(range(3), repeat=5):
    for mask in range(32):
        groups = [{i for i, s in enumerate(side) if s == j} for j in (1, 2)]
        returned = {i for i in range(5) if mask >> i & 1}
        prices = [(3, Fraction(3, 512)), (5, Fraction(3, 256))]
        combined = prod(prices[s-1][i in returned] for i, s in enumerate(side) if s)
        split = prod(a**len(g-returned) * b**len(g & returned)
                     for g, (a, b) in zip(groups, prices))
        assert combined == split
        count += 1
print(count, "disjoint pairs checked")
