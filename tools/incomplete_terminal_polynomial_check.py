"""Check positive polynomial products and the ordering divisor at marker positions."""
from incomplete_terminal_round_check import node,marked
from math import comb,factorial
from fractions import Fraction as F

for r in range(2,29):
    l,b=(4,6) if r<4 else (6,7) if r<8 else (7,8)
    m,w=r*(b-l),8*(r-1)-r*l
    for h in range(1,5):
        def coeff(e):
            def linear(n,u,i):
                z = node(4,e,i) if e else marked(4,r,i)
                return F(comb(n,u),factorial(n))*z**u*2**(max(4-i,0)*(n-u))
            return sum(linear(h,x,3)*linear(4,h-x,7) for x in range(h+1))
        assert coeff(0)**m<=coeff(l)**(m-w)*coeff(b)**w
print("108 repair products")
