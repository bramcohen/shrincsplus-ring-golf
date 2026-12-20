"""Compare marked assignment bills and the extracted fresh and reuse product."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod

count = 0
for n in range(5):
    spots = range(n)
    for q in range(1, 5):
        for m in range(q+1):
            def rate(i, z):
                return F(i+z+1, 17)
            a = sum(rate(i, n) for i in range(m, q))
            for r in range(5):
                x = F(1, 5) if r else 0
                d = [F(z+1, 7)*(1+x*z) for z in spots]
                base = prod(1+a*b for b in d)
                bumps = prod(1+sum(rate(i, z)*d[z]/(1+a*d[z]) for z in spots)
                             for i in range(m))
                bill = 0
                for c in range(n+1):
                    for s in combinations(spots, c):
                        marks = sum(prod(b) for b in combinations(s, r))
                        col = sum(prod(rate(i, z) for i, z in zip(b, s))
                                  for b in permutations(range(q), c))
                        bill += prod(F(z+1, 7) for z in s)*marks*col
                assert x**r*bill <= base*bumps
                count += 1
print(count, "marked assignment bills checked")
