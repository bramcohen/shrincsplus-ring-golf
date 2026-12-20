"""Partition surviving spots into unmarked positions and marked returns."""
from fractions import Fraction as F
from math import prod
from itertools import product

count = 0
for n in range(7):
    for kinds in product(range(3), repeat=n):
        if kinds.count(1)!=kinds.count(2) or kinds.count(1)>2:
            continue
        def fee(i):
            return F(1,25)+F(i+1,128)
        plain = [z for z in range(n) if kinds[z]==0]
        returns = [z for z in range(n) if kinds[z]==2]
        surviving = [z for z in range(n) if kinds[z]!=1]
        assert prod(map(fee,plain))*prod(map(fee,returns))==prod(map(fee,reversed(surviving)))
        count += 1
print(count, "remaining site products checked")
