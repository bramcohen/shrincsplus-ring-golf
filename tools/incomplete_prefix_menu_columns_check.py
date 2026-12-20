"""Test menu pricing when individual layouts have different column costs."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(1, 7):
    for plans in product(range(3), repeat=n):
        for r in range(4):
            def factor(u):
                return 2*F(1, 2)**u
            def mass(i):
                return F(i+1, 128)
            def cost(i):
                return F(1+i, 64)**r
            direct = sum(factor(u)*mass(i)*cost(i) for i, u in enumerate(plans))
            def bound(u):
                slots = [i for i, v in enumerate(plans) if u == v]
                return factor(u)*sum(mass(i) for i in slots)*max(cost(i) for i in slots)
            assert direct <= sum(bound(u) for u in set(plans))
            count += 1
print(count, "menu price comparisons checked")
