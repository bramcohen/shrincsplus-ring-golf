"""Check positive marker extraction including the constant at zero."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

count = 0
for n in range(6):
    for prices in product((0, F(1, 3), 2), repeat=n):
        for x in (0, F(1, 25), F(3, 25), F(1, 5)):
            value = prod(1+x*p for p in prices)
            for r in range(n+2):
                coeff = sum(prod(s) for s in combinations(prices, r))
                assert x**r*coeff <= value
                if x == 0 and r == 0:
                    assert value == coeff
                count += 1
print(count, "positive extractions checked")
