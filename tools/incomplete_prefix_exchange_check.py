"""Compare weighted history sums to a uniform column ceiling."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod

count = 0
for q in range(2, 6):
    for c in range(2, q+1):
        sets = list(combinations(range(5), c))
        hist = range(3)
        def term(i, s):
            return F(i+1, 13)*sum(prod(F(i+z+j, 15) for z, j in zip(s, a))
                                   for a in permutations(range(q), c))
        costs = {(i, s): term(i, s) for s in sets for i in hist}
        cap = max(sum(costs[i, s] for i in hist) for s in sets)
        for r in range(q+1):
            marks = {s: sum(prod(b) for b in combinations(s, r)) for s in sets}
            charge = sum(sum(costs[i, s]*marks[s] for s in sets) for i in hist)
            assert charge <= cap*sum(marks.values())
            count += 1
print(count, "weighted history exchanges checked")
