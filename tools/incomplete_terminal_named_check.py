"""Sum actual assignments and compare with ordered marked positions."""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from math import factorial,prod
for n in range(1,6):
    for r in range(n+1):
        def weight(i,v):
            return Q(1+(i<r),2**(v+1))
        def menu(j):
            return (j%2,(j+1)%3)
        allowed=set()
        bill=0
        for marked in combinations(range(n),r):
            for order in permutations(range(n)):
                if tuple(i for i,x in enumerate(order) if x<r)!=marked:
                    continue
                for v in product(*(set(menu(j)) for j in range(n))):
                    row=tuple(v[order.index(i)] for i in range(n))
                    allowed.add(row)
                    bill+=prod(weight(i,row[i]) for i in range(n))
        assert sum(prod(weight(i,v[i]) for i in range(n)) for v in allowed)<=bill
print("20 weighted assignment covers")
