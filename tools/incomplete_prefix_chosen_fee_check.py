"""Check the product on marked spots for zero, one and two opposite returns."""
from fractions import Fraction as F
from itertools import product
from math import prod
count = 0
for p in (F(1,125), F(1,100)):
    for levels in product(range(-1,10),repeat=2):
        pairs = [((i,side),(10,side)) for side,i in enumerate(levels) if i>=0]
        chosen = {z for pair in pairs for z in pair}
        def b(z):
            return F(z[1]+1,128)
        def fee(z):
            return F(1,24)*(1+b(z)/p) if z[0]==10 else p*max(1,F(24,2**(10-z[0])))
        bits = sum(10-a[0] for a,_ in pairs)
        assert F(1,2**bits)*prod(p+b(z) for _,z in pairs) <= prod(map(fee,chosen))
        count += 1
print(count, "marked spot products checked")
