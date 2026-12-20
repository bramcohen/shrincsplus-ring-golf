"""Check the scalar price against its term in the marked subset expansion."""
from fractions import Fraction as F
from math import prod
from itertools import product

count = 0
for n in range(1,7):
    for cases in product(range(3), repeat=n):
        if cases.count(1)!=cases.count(2) or cases.count(1)>2:
            continue
        for p in (F(1,25), F(7,1000)):
            def cost(i):
                return p+F(i+1,256)
            def marked(i):
                if cases[i]==1:
                    return p*max(1,F(24,2**(10-i)))
                return F(1,24)*cost(i)/p
            charge = prod(F(1,2**(10-i)) for i,x in enumerate(cases) if x==1)
            exact = charge*prod(cost(i) for i,x in enumerate(cases) if x!=1) if 2 in cases else 0
            term = prod(marked(i) if x else cost(i) for i,x in enumerate(cases)) if 2 in cases else 0
            assert exact <= term
            count += 1
print(count, "scalar subset terms checked")
