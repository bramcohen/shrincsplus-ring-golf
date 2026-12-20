"""Charge a union of earlier roles covered by possibly overlapping later roles."""
from fractions import Fraction
from itertools import combinations

roles = [(d, z, suffix) for d in (0, 1, 2) for z in (0, 1) for suffix in (0, 1)]
count = 0
for size in range(5):
    for selected in combinations(roles, size):
        earlier = {((z-u)*1025**d % 2049, u + (suffix << d))
                   for d, z, suffix in selected for u in range(1 << d)}
        assert Fraction(len(earlier), 16) <= sum(Fraction(1 << d, 16) for d, _, _ in selected)
        count += 1
print(count, "overlapping covers checked")
