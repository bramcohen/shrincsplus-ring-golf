"""A minimal set has no names beyond those in the retained slot and guard lists."""
from itertools import product
for n in range(1,6):
    names = range(n)
    for owners in product(names,repeat=5):
        used = set(owners)
        def passes(s):
            return all(i in s for i in owners)
        assert passes(used)
        assert all(not passes(used-{j}) for j in used)
        assert all(passes(set(names)-{j}) for j in set(names)-used)
print("4425 labelled plans")
