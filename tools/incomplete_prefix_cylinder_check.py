"""Check disjointness of the prefix cylinders on fixed primary marks."""
from itertools import product

count = 0
for q in range(1, 4):
    for marks in product((None, 0, 1), repeat=q):
        cylinders = {}
        for target, helpers in product(range(4), product(range(4), repeat=q)):
            if any(m is not None and x % 2 != m for m, x in zip(marks, helpers)):
                continue
            key = target//2, tuple(x//2 for x in helpers)
            cylinders.setdefault(key, set()).add((target, helpers))
        assert sum(map(len, cylinders.values())) == len(set().union(*cylinders.values()))
        count += 1
print(count, "disjoint prefix partitions checked")
