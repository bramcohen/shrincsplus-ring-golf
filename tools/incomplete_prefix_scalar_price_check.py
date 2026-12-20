"""Check scalar prices with unused nonnegative degree allowances."""
from fractions import Fraction as F
from math import prod

count = 0
for q in range(1, 9):
    M = [F(i+1, 32) for i in range(q+1)]
    p = F(1, 25)
    for c in range(q+2):
        degrees = range(q+1-c)
        premium = max((M[e+c]/p**e for e in degrees), default=F())
        for d in range(q+1):
            price = prod(p+F(i+1, 128) for i in range(d))
            for bits in range(4):
                scalar = F(1, 2)**bits*price
                mixed = scalar*premium+sum(F(e, 256)*M[e+c] for e in degrees)
                assert F(1, 2)**bits*(premium*price) <= mixed
                count += 1
print(count, "mixed scalar comparisons checked")
