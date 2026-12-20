"""Check that a shared threshold prices every subset of a fixed size."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(8):
    for d in range(4):
        for c in range(n+1):
            def rate(i, z):
                return F((i+z)%4+1, 128)
            def cap(i):
                t = F(i+1, 128)
                return c*t+sum(max(rate(i,z)-t, 0) for z in range(n))
            for s in combinations(range(n), c):
                direct = prod(F(1, 25)+sum(rate(i,z) for z in s) for i in range(d))
                assert direct <= prod(F(1, 25)+cap(i) for i in range(d))
                count += 1
print(count, "shared subset comparisons checked")
