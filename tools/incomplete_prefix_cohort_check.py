"""Check ordered moment aggregation for partial sets of label orders."""
from itertools import combinations, permutations
from fractions import Fraction as F
from math import factorial, prod

count = 0
for q in range(1, 7):
    for d in range(q+1):
        for stop in range(3):
            r = [F(y+1+stop, 23) for y in range(q)]
            full = factorial(d)*sum(prod(c) for c in combinations(r, d))
            selected = sum(prod(r[i] for i in xs) for xs in permutations(range(q), d)
                           if not xs or xs[0] % 3 == stop)
            assert selected <= full
            count += 1
print(count, "ordered subfamily bounds checked")
