"""Check forest upper bounds on subfamilies including empty fibers."""
from itertools import combinations
from math import prod

count = 0
for c in range(5):
    full = list(combinations(range(4), c))
    for mask in range(1 << len(full)):
        group = [s for i, s in enumerate(full) if mask >> i & 1]
        for r in range(c+2):
            def value(family):
                return sum(prod(x+1 for x in u) for s in family for u in combinations(s, r))
            assert value(group) <= value(full)
            count += 1
print(count, "forest subfamily bounds checked")
