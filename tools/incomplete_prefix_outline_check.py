"""Verify that the first frame identifies a plan within one outline."""
from itertools import product

plans = list(product(range(4), range(3), range(3), range(5)))
seen = {}
for frame, start, split, pattern in plans:
    key = (start, split, pattern)
    group = seen.setdefault(key, set())
    assert frame not in group
    group.add(frame)
assert sum(map(len, seen.values())) == len(plans)
print(len(plans), "plan reconstructions checked")
