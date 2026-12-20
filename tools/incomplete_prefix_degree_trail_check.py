"""Compare limited reuse with all coefficients of the trail product."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
count = 0
for n in range(7):
    b = [F(i+1,128) for i in range(n)]
    coeff = [F(0)]*(n+1)
    for take in product((False, True), repeat=n):
        coeff[n-sum(take)] += prod(x for x,t in zip(b,take) if t)
    for c in range(7):
        for e in range(n+2):
            @lru_cache(None)
            def reuse(i,r):
                if i == n:
                    return int(n+r == e+c)
                return reuse(i+1,r) + (b[i]*reuse(i+1,r-1) if r else 0)
            assert reuse(0,c) == (coeff[e] if n-c <= e <= n else 0)
            count += 1
print(count, "limited reuse coefficients checked")
