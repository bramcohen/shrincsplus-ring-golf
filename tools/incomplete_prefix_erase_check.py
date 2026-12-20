"""Check erasing a common head commutes with the marked sum update."""
from itertools import combinations
from math import prod

count = 0
for z in range(7):
    for c in range(1, 8):
        family = [set(s) for s in combinations(range(7), c) if z in s]
        tails = {frozenset(s-{z}) for s in family}
        assert len(family) == len(tails)
        def coeff(xs, r):
            return sum(prod(u) for s in xs for u in combinations(s, r))
        for r in range(c+2):
            extra = z*coeff(tails, r-1) if r else 0
            assert coeff(family, r) == coeff(tails, r)+extra
            count += 1
print(count, "marked sums over common heads checked")
