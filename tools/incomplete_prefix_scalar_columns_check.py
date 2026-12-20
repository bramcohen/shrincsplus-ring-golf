"""Test factoring the common premium after maximizing prices by outline."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for n in range(1, 6):
    for keys in product(range(3), repeat=n):
        for premium in (F(), F(3, 4)):
            def price(i):
                return F(1, 2)**keys[i]*prod(F(i+z+1, 1024) for z in range(keys[i]))
            def ceiling(o):
                return max(price(i) for i in range(n) if keys[i] == o)
            def mass(i):
                return F(i+1, 16)
            direct = sum(2*mass(i)*premium*price(i) for i in range(n))
            assert direct <= 2*premium*sum(ceiling(o) for o in set(keys))
            count += 1
print(count, "common premium comparisons checked")
