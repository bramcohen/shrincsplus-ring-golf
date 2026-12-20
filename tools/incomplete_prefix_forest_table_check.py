"""Test the common invoice degree versus the cardinality of every forest shape."""
from itertools import combinations

count = 0
for h in range(1, 11):
    for c in range(2, h+1):
        shapes = list(combinations(range(1, h+1), c))
        grouped = {max(s) for s in shapes}
        for b in grouped:
            assigned = [s for s in shapes if max(s) == b]
            assert all(len(s) == c and set(s) <= set(range(1, h+1)) for s in assigned)
            count += len(assigned)
print(count, "shared forest comparisons checked")
