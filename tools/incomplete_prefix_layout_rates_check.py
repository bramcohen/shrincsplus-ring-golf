"""Compare history-dependent prices and the layout-only column relaxation."""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import prod

count = 0
for q in range(1, 6):
    for n in range(5):
        for spots in combinations(range(4), n):
            rate = lambda a, z: F(a+z+1, 13)
            full = sum(prod(rate(a, z) for a, z in zip(b, spots))
                       for b in permutations(range(q), n))
            for j in range(3):
                restricted = sum(prod(rate(a, z)*((a+z) % 3 != j) for a, z in zip(b, spots))
                                 for b in permutations(range(q), n))
                assert 0 <= restricted <= full
                count += 1
print(count, "layout price relaxations checked")
