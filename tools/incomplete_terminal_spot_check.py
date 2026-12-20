"""Choosing the marked positions produces the binomial term in one spot."""
from itertools import combinations
from math import comb, prod
from fractions import Fraction as Q
count=0
for n in range(1,11):
    for r in range(n+1):
        total=sum(prod(Q(3,5) if i in s else Q(7,11) for i in range(n))
                  for s in combinations(range(n),r))
        assert total==comb(n,r)*Q(3,5)**r*Q(7,11)**(n-r)
        count+=1
print(count,"explicit spot sums")
