"""Verify premium padding including degrees beyond the helper count."""
from fractions import Fraction as F
from math import prod

count = 0
for q in range(1, 10):
    def moment(n):
        return prod(F(max(0, q-i), 1024) for i in range(n))
    for c in range(q+1):
        for p in (F(1, 1000), F(3, 500), F(1, 25)):
            premium = max(moment(m)/p**(m-c) for m in range(c, q+1))
            for d in range(q+1):
                for n in range(max(0, c-d), q+2):
                    fresh = prod(F(max(0, q-d-i), 2048) for i in range(n))
                    assert p**c*moment(d)*fresh <= premium*p**d*p**n
                    count += 1
print(count, "shifted premium comparisons checked")
