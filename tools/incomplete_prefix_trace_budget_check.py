"""Check the scale and averaging in a degree-indexed trace budget."""
from itertools import product
from fractions import Fraction as F
from math import prod, factorial
count = 0
for q in range(1,5):
    samples = list(product(range(2),repeat=q))
    for d in range(q+1):
        for scale in (F(1,2048),F(9,16384)):
            def raw(x,y):
                return [factorial(d)*prod(1+x[i]+y[i] for i in s)
                        for s in product(range(q),repeat=d) if len(set(s))==d]
            average = sum(sum(raw(x,y)) for x in samples for y in samples)/F(len(samples)**2)
            scaled = sum(sum(v*scale**d for v in raw(x,y)) for x in samples for y in samples)
            assert scaled/len(samples)**2 == scale**d*average
            count += 1
print(count, "trace budget comparisons checked")
