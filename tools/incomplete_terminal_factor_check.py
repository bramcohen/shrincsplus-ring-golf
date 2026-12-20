"""Weighted subset sums agree with the factorial of the full two-color set."""
from math import factorial
from itertools import combinations
from fractions import Fraction as Q

def factor(m,d):
    return factorial(d)*factorial(m-d)

for n in range(10):
    for r in range(n+1):
        price = Q(3*r+1,n+1)
        for m in range(n+1):
            for d in range(min(r,m)+1):
                choices=[s for s in combinations(range(n),m) if sum(i<r for i in s)==d]
                total=sum(factor(m,d)*factor(n-m,r-d)*price for _ in choices)
                assert total<=factor(n,r)*price
                if choices:
                    assert total==factor(n,r)*price
print("all weighted subsets through nine names")
