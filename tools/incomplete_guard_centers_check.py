"""Check the centre split and both factorials at every cut-44 size."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial as fac

for h in range(5):
    for r in range(h+1):
        def price(d,m):
            return F(6**m*(1+d+2*m),1020**(h+1))
        total = sum(price(sum(e),h-sum(e)) for e in product(range(2),repeat=h))
        split = sum(price(d,h-d)/(fac(d)*fac(h-d)) for d in range(h+1))
        assert total == fac(h)*split
        assert total == fac(r)*fac(h-r)*comb(h,r)*split
print("15 centre and marking splits")
