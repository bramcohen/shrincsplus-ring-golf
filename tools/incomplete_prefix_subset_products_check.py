"""Expand independent per-spot charges over possible subsets of returns."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(9):
    tiles = set(range(n))
    for p in (F(), F(1, 25)):
        def head(i):
            return p*max(1,F(24,2**(10-i)))
        def alias(i):
            return min(F(1,24), F(1,2**(1+i)))
        def bonus(i):
            return 1+F(i,16)
        def cost(s):
            return prod(map(alias,s))*prod(map(head,tiles-set(s)))*prod(map(bonus,tiles))
        expanded = sum(cost(s) for k in range(n+1) for s in combinations(tiles,k))
        assert expanded == prod((alias(i)+head(i))*bonus(i) for i in tiles)
        for limit in range(3):
            assert sum(cost(s) for k in range(limit+1) for s in combinations(tiles,k)) <= expanded
            count += 1
print(count, "subset product comparisons checked")
