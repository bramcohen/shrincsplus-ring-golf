"""Check that the area base can be taken outside the route sum."""
from fractions import Fraction as F
from math import prod
from itertools import product
count = 0
for p in (F(), F(1,25)):
    for d in product((F(0),F(1,5),F(5,2)),repeat=4):
        base = prod(1+p*x for x in d)
        scale = F(1,8)
        def fee(y):
            return 1+sum(F(1,2**(1+abs(i-y)))*x/(1+p*x) for i,x in enumerate(d))
        for n in range(5):
            assert all(fee(y) >= 1 for y in range(n))
            a = F(1,4)*scale*p**n*base*prod(map(fee,range(n)))
            assert a == scale*base*(F(1,4)*prod(p*fee(y) for y in range(n)))
            count += 1
print(count, "area products checked")
