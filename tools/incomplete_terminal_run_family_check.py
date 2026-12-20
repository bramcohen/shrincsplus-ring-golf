"""Group continuations by the active part of a word run."""
from itertools import product

count = 0
for n in range(6):
    for valid in product(range(2), repeat=n):
        partial = {}
        for xs in product(range(3), repeat=n):
            key = tuple(x for i,x in enumerate(xs) if valid[i])
            extended = tuple(x if valid[i] else 0 for i,x in enumerate(xs))
            assert partial.setdefault(key,extended) == extended
            count += 1
        assert len(set(partial.values())) == 3**sum(valid)
print(count, "restricted run families")
