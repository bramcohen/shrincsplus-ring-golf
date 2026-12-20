"""Split prefix fees by stage across all disjoint owner classes."""
from fractions import Fraction
from itertools import product
from math import prod

count = 0
for n in range(6):
    for labels in product(range(4), repeat=n):
        k = {i for i,a in enumerate(labels) if a == 1}
        v = {i for i,a in enumerate(labels) if a == 2}
        first = {i for i,a in enumerate(labels) if a in (0,1)}
        def one(i):
            return Fraction(i+1, 2**(1+i%4))
        def second(i):
            return Fraction(1,2**(1+i%3))
        direct = prod(one(i)*(second(i) if i in k else 1) for i in first|v)
        assert direct == prod(one(i) for i in first)*prod(second(i) for i in k)*prod(one(i) for i in v)
        count += 1
print(count, "prefix products")
