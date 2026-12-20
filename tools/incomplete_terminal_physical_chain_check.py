"""Check the state presented to each physical word and the residual guard set."""
from itertools import product
count = 0
for n in range(7):
    for assignment in product(range(6), repeat=n):
        s = set(range(n))
        groups = [{i for i,g in enumerate(assignment) if g == j} for j in range(6)]
        v, k, h, u, j, f = groups
        first = v|k
        rest = s-first-h
        assert k.isdisjoint(rest) and u <= rest and j <= rest-u
        assert rest-u-j == f
        assert (s-k)-(u|v)-(h|j) == f
        count += 1
print(count, "physical chain states")
