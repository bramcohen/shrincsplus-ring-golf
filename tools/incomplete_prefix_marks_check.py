"""Unused helper labels have zero price in degrees above one."""
from itertools import combinations, permutations
from math import prod

cases = 0
for n in range(1, 7):
    for k in range(n+1):
        prices = [2**(i % 4)-1 for i in range(k)]
        for js in permutations(range(n), k):
            billed = [0]*n
            for j, fee in zip(js, prices):
                billed[j] = fee
            for r in [0]+list(range(2, n+1)):
                assert sum(map(prod, combinations(prices, r))) == sum(map(prod, combinations(billed, r)))
                cases += 1
print(cases, "injected marking prices checked")
