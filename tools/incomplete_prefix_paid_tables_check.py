"""Confirm a shared outline table may cover more than one target bucket."""
from fractions import Fraction as F
from itertools import product

count = 0
for n in range(6):
    for owners in product(range(3), repeat=n):
        S = set(range(n))
        for i in range(3):
            used = {o for o in S if owners[o] == i}
            for degree in range(3):
                def price(o):
                    return F(1+o+degree, 256)
                assert used <= S and sum(map(price, used)) <= sum(map(price, S))
                count += 1
print(count, "shared table comparisons checked")
