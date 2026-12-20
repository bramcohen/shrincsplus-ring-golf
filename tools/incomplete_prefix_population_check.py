"""Compare disjoint prefix mass with its containing event."""
from fractions import Fraction as F

count = 0
for n in range(1, 9):
    for mask in range(1 << n):
        event = [i for i in range(n) if mask >> i & 1]
        for limit in range(4):
            groups = [[i for i in event if i % 4 == j] for j in range(limit)]
            assert sum(F(len(g), n) for g in groups) <= F(len(event), n)
            count += 1
print(count, "population comparisons checked")
