"""Regroup positive marked assignments by their actual marked subset."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

for n in range(1, 10):
    pool = range(n)
    subsets = [u for k in pool for u in combinations(pool, k+1)]
    primary = lambda s: F(sum(s)+1, 1 << len(s))
    label = lambda u: prod(i+1 for i in u)
    lag = lambda s, u: F(1, 1 << (len(u)*len(s)))
    old = sum(primary(s)*(1+sum(label(u)*lag(s, u) for u in subsets
                                if len(u) >= 2 and set(u) <= set(s))) for s in subsets)
    grouped = sum(label(u)*sum(primary(s)*lag(s, u) for s in subsets if set(u) <= set(s))
                  for u in [()] + subsets if len(u) != 1)
    assert old == grouped
print("all nonempty subsets through nine helpers")
