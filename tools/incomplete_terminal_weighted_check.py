"""A shape requiring every predecessor choice pays at most their summed masses."""
from itertools import product
from fractions import Fraction as Q

count=0
for h in range(5):
    for late in range(h+1):
        b = 2**late
        for hits in product(range(2),repeat=b):
            assert Q(b,4**(h+1))*all(hits) <= Q(sum(hits),4**(h+1))
            count+=1
print(count, "predecessor coverage patterns")
