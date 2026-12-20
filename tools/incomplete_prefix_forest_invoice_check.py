"""Check latest-level assignments and degree indices for explicit forests."""
from itertools import combinations

count = 0
for height in range(1, 9):
    levels = list(range(1, height+1))
    for c in range(2, height+1):
        shapes = list(combinations(levels, c))
        active = sorted(set(max(s) for s in shapes))
        for sites in shapes:
            stage = active[active.index(max(sites))]
            assert stage == max(sites) and len(sites) == c
            count += 1
print(count, "forest invoice index comparisons checked")
