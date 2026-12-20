"""Keep the repair coordinates and erase unrelated roles in a history key."""
from itertools import product
count = 0
for n in range(6):
    for repairs in product(range(2),repeat=n):
        seen = set()
        for roles in product(range(3),repeat=n):
            key = tuple(x if hit else None for x,hit in zip(roles,repairs))
            seen.add(key)
            count += 1
        assert len(seen) == 3**sum(repairs)
print(count, "entry keys")
