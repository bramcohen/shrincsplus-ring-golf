"""Commuting shape charges with two conditional mask means and guard draws."""
from fractions import Fraction as Q
from itertools import product

for n in range(4):
    shapes = range(1<<n)
    weights = {x:Q(x+1,2**(n+1)) for x in shapes}
    def outcomes():
        for target in (0,1):
            for row in product((0,1), repeat=n):
                yield tuple(x<target for x in row), Q(1,2**(n+1))
    def event(x,a,b,z):
        return (x+sum(a)+2*sum(b)+z)%3==0
    draws = [(a,b,z,p*q/2) for (a,p),(b,q),z in product(outcomes(),outcomes(),(0,1))]
    lhs = sum(weights[x]*sum(w for a,b,z,w in draws if event(x,a,b,z)) for x in shapes)
    rhs = sum(w*sum(weights[x] for x in shapes if event(x,a,b,z)) for a,b,z,w in draws)
    assert lhs==rhs
print("weighted shape sums for zero through three helpers")
