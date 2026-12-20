"""Compare sums of frame moments with the full stopped moment."""
from fractions import Fraction as F
from itertools import combinations

count = 0
for n in range(1, 7):
    for degree in range(6):
        def cost(x, z):
            return F(1+x+z, 128)*F(1+z, 2048)**degree
        rows = [(x, z) for x in range(n) for z in range(x%4)]
        full = sum((cost(x, z) for x, z in rows), F())/n
        for r in range(5):
            for frames in combinations(range(4), r):
                parts = [sum((cost(x, z) for x, z in rows if x%4 == f), F())/n
                         for f in frames]
                assert sum(parts) <= full
                count += 1
print(count, "frame moment comparisons checked")
