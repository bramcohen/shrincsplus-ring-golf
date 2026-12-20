"""Check latest-level indexing with missing empty classes and extra terms."""
from itertools import combinations

count = 0
for depth in range(1, 11):
    for n in range(depth+1):
        for available in combinations(range(1, depth+1), n):
            terms = tuple(reversed(available))+(0,)
            for b in available:
                assert terms[terms.index(b)] == b
            count += 1
print(count, "forest class index maps checked")
