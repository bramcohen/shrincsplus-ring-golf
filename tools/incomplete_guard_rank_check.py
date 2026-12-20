"""Uniform final symbols after restriction to a labelled subset of coordinates."""
from fractions import Fraction as F
from itertools import product, combinations

for m in range(1,6):
    for h in range(m+1):
        for s in combinations(range(m),h):
            def score(b):
                return sum((i+1)*x for i,x in enumerate(b))**2
            expanded = sum(score([xs[i]%3 for i in s]) for xs in product(range(6),repeat=m))
            compact = sum(map(score,product(range(3),repeat=h)))
            assert F(expanded,6**m) == F(compact,3**h)
print("62 rank restrictions")
