"""Guard prices with center, unmarked and marked fresh labels."""
from itertools import product
from fractions import Fraction as Q
from math import prod

count = 0
for n in range(5):
    for roles in product(range(5),repeat=n):
        marked = sum(x>=3 for x in roles)
        plain = sum(x in (1,2) for x in roles)
        branches = 2**sum(x in (2,4) for x in roles)
        rates = [1,Q(5,7),Q(3,7),Q(9,11),Q(8,11)]
        cost = prod(Q(rates[x],2 if x in (2,4) else 4) for x in roles)
        assert cost <= Q(branches,4**n)*rates[1]**plain*rates[3]**marked
        count += 1
print(count,"priced groups")
