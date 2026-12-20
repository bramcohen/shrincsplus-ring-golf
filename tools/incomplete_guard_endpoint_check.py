"""Endpoint normalization for each possible guard size and mark count."""
from fractions import Fraction as F
from math import comb, factorial as fac

for h in range(5):
    for r in range(h+1):
        for a in range(7):
            for e in (4,6,7,8):
                p,q = 2**a,F(2**a+e,8)
                bill = sum(F(6**(h-d)*(1+d),fac(d)*fac(h-d)) for d in range(h+1))
                lin = comb(h,r)*p**(h-r)*q**r
                assert F(fac(r)*fac(h-r),2048**h)*bill*lin == bill*fac(h)*p**(h-r)*q**r/2048**h
print("420 normalized guard endpoints")
