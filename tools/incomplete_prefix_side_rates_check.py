"""Compare direct scalar and area invoices with independent trail charges."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

count = 0
for n in range(7):
    route = list(range(n))
    for p in (F(1,250), F(1,25)):
        for c in (0,1,2):
            def b(i):
                return c*F(i+1,256)
            def extra(i):
                return 1 + b(i)/(1+p*b(i))
            scale = F(1,4)*prod(1+p*b(i) for i in route)
            a = d = F()
            for k in range(min(2,n//2)+1):
                for s in combinations(route[n//2:], k):
                    a += F(1,32)**k*prod(p+b(i) for i in route[k:])
                    d += F(1,32)**k*scale*p**(n-k)*prod(map(extra,route[k:]))
            assert a <= prod((p+F(1,32))*(1+b(i)/p) for i in route)
            assert d <= scale*prod((p+F(1,32))*extra(i) for i in route)
            count += 1
print(count, "joint scalar and area comparisons checked")
