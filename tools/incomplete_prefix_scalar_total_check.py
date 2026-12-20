"""Factor the scalar reuse ceiling into a power and spot bonuses."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for n in range(6):
    for p in (F(1,100), F(1,25), F(3,10)):
        for b in product((F(0), F(1,80), F(1,20)), repeat=n):
            assert prod(p+x for x in b) == p**n * prod(1+x/p for x in b)
            count += 1
print(count, "scalar ceiling products checked")
