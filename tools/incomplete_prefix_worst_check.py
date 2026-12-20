"""Compare plan charges with their largest represented column cost."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 6):
    for labels in product(range(3), repeat=n):
        for costs in product((0, 1, 4), repeat=n):
            masses = [F(i+1, 64) for i in range(n)]
            direct = sum(c*m for c, m in zip(costs, masses))
            top = sum(max(c for c, u in zip(costs, labels) if u == v) *
                      sum(m for m, u in zip(masses, labels) if u == v) for v in set(labels))
            assert direct <= top
            count += 1
print(count, "plan maximum comparisons checked")
