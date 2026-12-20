"""Charge every realized choice to its compatible selected guard sets."""
from itertools import product, combinations

count = 0
for n in range(6):
    for fresh in range(5):
        sets = [set(c) for d in range(min(n,4-fresh)+1) for c in combinations(range(n),d)]
        for xs in product(range(2), repeat=n):
            needed = {i for i,x in enumerate(xs) if x}
            if len(needed)+fresh<=4:
                assert any(needed<=s for s in sets)
                count += 1
print(count, "guard covers")
