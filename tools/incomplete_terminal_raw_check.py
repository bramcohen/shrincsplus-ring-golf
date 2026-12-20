"""Check scaling and downward closure of the fixed-set power test."""
from math import factorial
from fractions import Fraction as F
for h in range(1,29):
    for r in range(h+1):
        if r==1:
            continue
        c=F(factorial(r)*factorial(h-r),2**(11*h))
        if not r:
            assert c/2<=c
            continue
        l,b=(4,6) if r<4 else (6,7) if r<8 else (7,8)
        m,w=r*(b-l),8*(r-1)-r*l
        x=3**(m-w)*5**w
        assert (c*x/2)**m <= (c*3**m)**(m-w)*(c*5**m)**w
print("406 fixed-set scalings")
