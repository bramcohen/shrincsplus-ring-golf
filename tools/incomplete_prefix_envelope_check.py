"""Test overlap removal in the marked area product on small spot sets."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(6):
    for opening in (0, F(1, 9), 1):
        for x in (0, F(1, 25), F(3, 25), F(1, 5)):
            spots = tuple(range(n))
            d = {z: F(z+1, 7)*(1+x*z) for z in spots}
            def rate(i, z):
                return F(i+z, 13)
            def roll(m, s):
                if not m:
                    return opening**len(s)
                return roll(m-1, s)+sum(rate(m, z)*roll(m-1, s-{z}) for z in s)
            base = prod(1+opening*d[z] for z in spots)
            for m in range(4):
                charge = sum(prod(d[z] for z in s)*roll(m, set(s))
                             for r in range(n+1) for s in combinations(spots, r))
                bumps = prod(1+sum(rate(i, z)*d[z]/(1+opening*d[z]) for z in spots)
                             for i in range(1, m+1))
                assert charge <= base*bumps
                count += 1
print(count, "marked area envelope comparisons checked")
