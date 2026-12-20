"""Projection counts including a separate target and a proper helper subset."""
from itertools import product, combinations
from collections import Counter

for n in range(5):
    for k in range(n+1):
        for s in combinations(range(n), k):
            proj = Counter((x[0], *(x[i+1] for i in s))
                           for x in product(range(4), repeat=n+1))
            assert len(proj) == 4**(k+1)
            assert set(proj.values()) == {4**(n-k)}
print("31 target and subset projections")
