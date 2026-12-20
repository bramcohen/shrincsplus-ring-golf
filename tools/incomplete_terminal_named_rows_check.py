"""Compare named recursive assignments and the two-index repair convolution."""
from functools import cache
from itertools import combinations
from math import factorial,comb

def spot(j,n,r):
    return 0 if n==0 else comb(n,r)*(j+1)**r

def factor(n,r):
    return factorial(r)*factorial(n-r)

@cache
def named(s,j):
    if j==0:
        return int(not s)
    return sum(factor(m,sum(t))*spot(j,m,sum(t))*named(tuple(s[i] for i in range(len(s)) if i not in I),j-1)
               for m in range(1,len(s)+1) for I in combinations(range(len(s)),m)
               for t in [tuple(s[i] for i in I)])

@cache
def fold(n,r,j):
    if j==0:
        return int(n==r==0)
    return sum(spot(j,m,d)*fold(n-m,r-d,j-1) for m in range(n+1) for d in range(r+1))

for n in range(10):
    for r in range(n+1):
        for j in range(5):
            assert named((1,)*r+(0,)*(n-r),j)==factor(n,r)*fold(n,r,j)
print("275 named repair convolutions")
