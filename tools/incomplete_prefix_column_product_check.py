"""Compare premium product prices with exact columns at every admissible shift."""
from fractions import Fraction as F
from itertools import permutations
from math import prod

count = 0
for q in range(1, 6):
    moments = [sum(prod(F(i+1, 2048) for i in xs)
                   for xs in permutations(range(q), m)) for m in range(q+1)]
    for d in range(q+1):
        def rate(i, z):
            return F(i+z+1 if i < d else 1, 2048)
        for r in range(6):
            bill = sum(prod(rate(i, z) for z, i in enumerate(xs))
                       for xs in permutations(range(q), r))
            for c in range(r+1):
                for p in (F(1, 500), F(1, 25)):
                    premium = max((moments[m]/p**(m-c) for m in range(c, q+1)), default=F())
                    prices = prod(p+sum(rate(i, z) for z in range(r)) for i in range(d))
                    assert moments[d]*bill <= premium*p**(r-c)*prices
                    count += 1
print(count, "column product comparisons checked")
