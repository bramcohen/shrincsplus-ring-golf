"""Count survivors and marked arrivals and intersect masks on disjoint labels."""
from itertools import product

count = 0
for n in range(6):
    for xs in product(range(8), repeat=n):
        old = {i for i, x in enumerate(xs) if x < 2}
        new = {i for i, x in enumerate(xs) if 2 <= x < 6}
        marked = {i for i, x in enumerate(xs) if x >= 4}
        live = {i for i, x in enumerate(xs) if x%2}
        mask = 15
        for i in old | new:
            mask &= xs[i]
        assert len(live & (old | new)) == len(live & old) + len(live & new)
        assert len(new & marked) == sum(xs[i] >= 4 for i in new)
        for j in range(4):
            assert bool(mask & (1 << j)) == all(xs[i] & (1 << j) for i in old | new)
        count += 1
print(count, "word states")
