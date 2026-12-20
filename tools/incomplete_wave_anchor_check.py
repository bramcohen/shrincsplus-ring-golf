"""Possible earlier anchors before a fixed later contact preserve total bit mass."""
from fractions import Fraction
from itertools import combinations

count = 0
for start in (0, 4):
    for gap in range(5):
        rows = [(start+gap, z, suffix) for z in (0, 1) for suffix in range(3)]
        for n in range(7):
            for data in combinations(rows, n):
                covered = {((z-u)*1025**gap % 2049, u+(bits << gap))
                           for _, z, bits in data for u in range(1 << gap)}
                assert len(covered)*Fraction(1, 2**(18-start)) <= len(data)*Fraction(1, 2**(18-start-gap))
                count += 1
print(count, "anchored families checked")
