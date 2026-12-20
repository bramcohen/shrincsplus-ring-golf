"""Compare marked area sums with the full premium at shift zero."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod

p = F(1, 25)
x = F(1, 5)
count = 0
for q in range(1, 5):
    moments = [sum(prod(F(i+1, 2048) for i in xs)
                   for xs in permutations(range(q), m)) for m in range(q+1)]
    premium = max(moments[m]/p**m for m in range(q+1))
    for d in range(q+1):
        def rate(i, z):
            return F(i+z+1 if i < d else 1, 2048)
        for n in range(5):
            sites = range(n)
            def marked(z):
                return F(z+1, 10)*(1+x*(z+1))
            base = prod(1+p*marked(z) for z in sites)
            bumps = prod(1+sum(rate(i,z)*marked(z)/(1+p*marked(z)) for z in sites)
                         for i in range(d))
            for r in range(4):
                total = F()
                for a in range(n+1):
                    for b in combinations(sites, a):
                        marks = sum(prod(z+1 for z in m) for m in combinations(b, r))
                        bill = sum(prod(rate(i,z) for i,z in zip(xs,b))
                                   for xs in permutations(range(q), a))
                        total += bill*prod(F(z+1, 10) for z in b)*marks
                assert moments[d]*x**r*total <= premium*p**d*base*bumps
                count += 1
print(count, "full marked premium comparisons checked")
