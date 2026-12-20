"""A repair layout reconstructs each physical role and its product price."""
from itertools import permutations
from math import prod
from fractions import Fraction as Q
count = 0
for n in range(1,7):
    roles = tuple(range(2,2+n))
    for order in permutations(range(n)):
        tiles=tuple(roles[i] for i in order)
        assert tuple(tiles[order.index(i)] for i in range(n))==roles
        for r in range(n+1):
            positions={j for j,i in enumerate(order) if i<r}
            assert prod(Q(1+(j in positions),t) for j,t in enumerate(tiles))==prod(
                Q(1+(i<r),t) for i,t in enumerate(roles))
            count+=1
print(count,"layout reconstructions and product prices")
