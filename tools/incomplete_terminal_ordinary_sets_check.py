"""Exhaust all legal run patterns in the two terminal words."""
from itertools import product

patterns = [(False,)*4]
patterns += [tuple(i <= d for i in range(4)) for d in range(5)]
for j in range(4):
    patterns += [tuple(i == j for i in range(4))]*2
    patterns += [tuple(j <= i <= d for i in range(4)) for d in range(j+1, 5)]
for i, j in product(range(len(patterns)), repeat=2):
    xs = patterns[i] + patterns[j]
    assert any(xs) == bool(i or j)
    assert any(xs[4:]) == bool(j)
print(2*len(patterns)**2, "ordinary contact cases")
