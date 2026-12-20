"""Check fresh helper counts after chronological last-use removal."""
from itertools import product
from fractions import Fraction as F

count = 0
for q in range(1, 7):
    for n in range(5):
        for labels in product(range(q), repeat=n):
            available = set(range(q))
            for label in labels:
                available.discard(label)
            assert sum((F(1, 2048) for _ in available), F(0)) == F(q-len(set(labels)), 2048)
            count += 1
print(count, "unused helper prices checked")
