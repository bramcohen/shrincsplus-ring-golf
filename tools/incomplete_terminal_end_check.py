"""A weighted sum over all selected subsets equals the seed bound at saturation."""
from math import factorial, comb
from itertools import combinations
from fractions import Fraction as Q
count=0
for n in range(10):
    for m in range(5):
        for r in range(m+1):
            rates = Q(2,5)**r*Q(3,4)**(m-r)
            sets = [T for d in range(min(n,4-m)+1) for T in combinations(range(n),d)]
            def unit(d):
                return Q(1,1+d+2*m)
            lhs = sum(factorial(m)*unit(len(T))*rates for T in sets)
            rhs = sum(comb(n,d)*unit(d) for d in range(min(n,4-m)+1))
            rhs *= comb(m,r)*rates*factorial(r)*factorial(m-r)
            assert lhs==rhs
            count+=1
print(count,"explicit subset sums")
