"""Check multiplicative bonuses before and after filtering a route."""
from itertools import product
from fractions import Fraction as F
from math import prod

count = 0
for n in range(6):
    for fees in product((F(1), F(5,4), F(2)), repeat=n):
        for mask in range(1<<n):
            assert prod(v for i,v in enumerate(fees) if mask>>i&1) <= prod(fees)
            count += 1
print(count, "bonus products checked")
