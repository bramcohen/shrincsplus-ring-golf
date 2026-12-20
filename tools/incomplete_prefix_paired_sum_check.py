"""Check the filtered sum over paired sets against the union of outlines."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(6):
    for flags in product(range(3),repeat=n):
        for m in range(3):
            pairs = [(i%2,f) for i,f in enumerate(flags) if f>0]
            def price(t):
                return F(t[1]+1,128) if t[0]>=m else F()
            assert sum(map(price,set(pairs))) <= sum(map(price,pairs))
            count += 1
print(count, "paired enumeration checks")
