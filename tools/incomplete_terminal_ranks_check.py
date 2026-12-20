"""Check column projection counts and the physical rank factorization."""
from itertools import product
from collections import Counter
from math import prod

radices = [255]*2 + [1445]*6 + [2025]*3 + [255]
assert prod(radices) == 255**15
for rows in (1, 2, 3):
    ranks = list(product(range(2), range(3), range(3), range(2)))
    counts = Counter(tuple(zip(*x))[1:] for x in product(ranks, repeat=rows))
    assert len(counts) == (3*3*2)**rows
    assert set(counts.values()) == {2**rows}
print("physical volume and all projections for 1 to 3 small rows")
