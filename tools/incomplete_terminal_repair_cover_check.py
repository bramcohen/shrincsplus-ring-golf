"""Reconstruct owner sets for nonempty repairs in each possible slot order."""
from itertools import permutations, product

count = 0
for n in range(6):
    for labels in product(range(4), repeat=n):
        for order in permutations(set(labels)):
            remaining = set(range(n))
            for j in order:
                row = {i for i, slot in enumerate(labels) if slot == j}
                assert 1 <= len(row) <= 28 and row <= remaining
                remaining -= row
            assert not remaining
            count += 1
print(count, "ordered covers")
