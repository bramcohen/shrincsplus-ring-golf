"""Recover one test per selected name in any disjoint pair."""
from itertools import product

count = 0
for owners in product(range(3), repeat=5):
    for flags in product((False, True), repeat=2):
        sets = [{j for j, x in enumerate(owners) if x == i} for i in (1, 2)]
        early = set().union(*(s for s, tag in zip(sets, flags) if tag))
        for j in sets[0] | sets[1]:
            picked = 0 if j in sets[0] else 1
            assert j in sets[picked] and flags[picked] == (j in early)
            count += 1
print(count, "selected tests checked")
