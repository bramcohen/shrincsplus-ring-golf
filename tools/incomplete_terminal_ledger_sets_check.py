"""Recombine disjoint ledger sets and recover a shape from its parts."""
from itertools import product

count = 0
for n in range(6):
    for xs in product(range(4),repeat=n):
        groups = [{i for i,x in enumerate(xs) if x==j} for j in range(4)]
        for roles in product(range(2),repeat=n):
            recovered = {i:roles[i] for group in groups for i in group}
            assert tuple(recovered[i] for i in range(n)) == roles
            count += 1
print(count, "recovered shapes")
