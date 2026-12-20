"""Aggregate paired flag bills for all start positions and cutoffs."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for n in range(7):
    for m in range(3):
        def price(i,y):
            return F(i+y+1,128) if i>=m else F()
        def pay(a):
            return int(a in (6,9,15))
        def walk(i,y,a):
            if i == n:
                return pay(a)
            bit = 1<<((i+2*y)%4)
            return price(i,y)*(walk(i+1,y,a)+(0 if a&bit else 2*walk(i+1,y,a|bit)))
        def bill(y):
            for mask in product(range(2),repeat=n):
                flags = [(i+2*y)%4 for i,x in enumerate(mask) if x]
                if len(flags)==len(set(flags)) and pay(sum(1<<i for i in flags)):
                    yield prod(price(i,y)*(1+x) for i,x in enumerate(mask))
        assert sum(sum(bill(y)) for y in range(n+1)) == sum(walk(0,y,0) for y in range(n+1))
        count += 1
print(count, "aggregate flag sums checked")
