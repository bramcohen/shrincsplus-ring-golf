"""Verify nonnegative prices for overlapping finite menus and images."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(6):
    for keys in product(range(4), repeat=n):
        menus = [{k,k+1} for k in keys]
        def price(i):
            return F(i, 8)
        assert sum(map(price, set().union(*menus))) <= sum(sum(map(price,s)) for s in menus)
        assert sum(map(price,set(keys))) <= sum(map(price,keys))
        count += 1
print(count, "overlap comparisons checked")
