"""Marginalize guard ranks down to selected contributors without changing multiplicity."""
from itertools import product, combinations
from collections import Counter

count = 0
for n in range(6):
    for k in range(min(n,4)+1):
        for subset in combinations(range(n),k):
            mass = Counter((x[0],tuple(x[1+i] for i in subset))
                           for x in product(range(3),repeat=n+1))
            assert len(mass)==3**(k+1)
            assert all(v==3**(n-k) for v in mass.values())
            count += 1
print(count,"guard rank marginals")
