"""Check nonnegative return sums against separate side budgets at each start."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for q in range(1, 5):
    paths = [u for n in range(q+1) for u in product(range(2), repeat=n)]
    for starts in range(5):
        def price(y, u):
            return prod(F(i+y+1, 16) for i in u)
        actual = sum(price(y,u)*price(y,v) for y in range(starts) for u in paths for v in paths
                     if len(u)+len(v) <= q)
        cap = sum(sum(price(y,u) for u in paths)**2 for y in range(starts))
        assert actual <= cap
        count += 1
print(count, "two-side sum comparisons checked")
