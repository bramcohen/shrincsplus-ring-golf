"""Normalize unused runs and masks without changing any comparison that matters."""
from itertools import product
count = 0
for n in range(5):
    for xs in product(range(6), repeat=n):
        active = {i for i,x in enumerate(xs) if x >= 2}
        normalized = [x if i in active else 0 for i,x in enumerate(xs)]
        assert all(normalized[i] == xs[i] for i in active)
        assert all(normalized[i] == 0 for i in set(range(n))-active)
        assert all((x >= 2) == (y >= 2) for x,y in zip(xs,normalized))
        count += 1
print(count, "normalized choices")
