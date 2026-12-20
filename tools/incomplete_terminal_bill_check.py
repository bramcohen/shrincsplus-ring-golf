"""Site normalization and ordering factors for all terminal set sizes."""
from math import factorial
from fractions import Fraction as Q

cases = 0
for h in range(1,29):
    for r in range(h+1):
        if r == 1:
            continue
        order = factorial(r)*factorial(h-r)
        scale = Q(1,2048)**h
        for x in (order-1,order,order+1):
            assert (x*scale <= Q(order,2**(11*h))) == (x<=order)
            cases += 1
print(cases, "terminal bill comparisons")
