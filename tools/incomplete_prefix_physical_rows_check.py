"""Compare flat frame-weighted ledgers with per-target charges and moments."""
from fractions import Fraction as F
from itertools import permutations
from math import prod

count = 0
for q in range(1, 5):
    for n in range(1, 6):
        def fee(x, z, i):
            return F(1+x+z+i, 2048)
        for frame in range(3):
            for degree in range(q+1):
                def price(x, z):
                    return sum(prod(fee(x, z, i) for i in keys)
                               for keys in permutations(range(q), degree))
                def mass(x, z):
                    return F(1+x+z, 64) if x%3 == frame else F()
                rows = [(x, z) for x in range(n) for z in range(x%4)]
                flat = sum(mass(x, z)/n*price(x, z) for x, z in rows)
                total = sum((mass(x, z)*price(x, z) for x, z in rows), F())
                assert flat == total/n
                count += 1
print(count, "frame ledger comparisons checked")
