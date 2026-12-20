"""Consume owner sets in fold order at both terminal cuts."""
from itertools import product

count = 0
for stages in (4,5):
    for n in range(7):
        for xs in product(range(stages), repeat=n):
            remaining = set(range(n))
            for j in range(stages-1):
                used = {i for i in remaining if xs[i] == j}
                assert used == {i for i, x in enumerate(xs) if x == j}
                remaining -= used
            assert remaining == {i for i, x in enumerate(xs) if x == stages-1}
            count += 1
print(count, "ordered ownership partitions")
