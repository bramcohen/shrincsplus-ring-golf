"""Check the weighted fiber bound for every subset of a 3 by 4 product."""
from itertools import product

pairs = list(product(range(3), range(4)))
for mask in range(1 << len(pairs)):
    a = [p for i, p in enumerate(pairs) if mask & (1 << i)]
    reps = {i for i, _ in a}
    weight = sum(i*(j+1) for i,j in a)
    largest = max((sum(j+1 for k,j in a if k == i) for i in reps), default=0)
    assert weight <= sum(reps)*largest
print(1 << len(pairs), "weighted fiber families")
