"""Expand a recurrence in subsets, with every possible initial flag mask."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
count = 0
for n in range(8):
    spots = set(range(n))
    def basic(z):
        return F(z+1,32)
    def selected(z):
        return F(1,24)
    def recurse(i,used):
        if i == n:
            return used+1
        bit = 1<<(i%4)
        return basic(i)*recurse(i+1,used) + (0 if used&bit else selected(i)*recurse(i+1,used|bit))
    for a in range(16):
        value = F()
        for k in range(n+1):
            for s in combinations(spots,k):
                flags = {z%4 for z in s}
                mask = sum(1<<b for b in flags)
                if len(flags)==k and not a&mask:
                    value += prod(map(basic,spots-set(s)))*prod(map(selected,s))*((a|mask)+1)
        assert value == recurse(0,a)
        count += 1
print(count, "initial-mask expansions checked")
