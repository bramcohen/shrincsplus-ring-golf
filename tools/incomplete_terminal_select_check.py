"""Deleting inner-only labels before charging the half-cone obligations."""
from itertools import combinations

def subsets(row):
    for h in range(len(row)+1):
        yield from map(frozenset,combinations(row,h))

for n in range(1,8):
    names = frozenset(range(n))
    for outer in subsets(names):
        for direct in subsets(names):
            def passes(s):
                return 0 in s and (bool(direct & s) or outer <= s)
            chosen = next(s for s in subsets(names) if passes(s))
            assert all(not passes(chosen-{i}) for i in chosen)
            assert chosen <= outer|direct|{0}
print("21844 restricted covers")
