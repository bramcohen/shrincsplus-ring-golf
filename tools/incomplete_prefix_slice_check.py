"""Check the factorization of the fixed-target charge including frame filtering."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0
for n in range(1, 6):
    for fees in product((F(1, 2048), F(1, 8)), repeat=n):
        for bits in range(5):
            for same in (False, True):
                weights = [F(i+1, 32) for i in range(n)]
                direct = sum(w*2*prod(fees[:i+1])*F(1, 2)**bits for i, w in enumerate(weights))
                grouped = sum(w*prod(fees[:i+1]) for i, w in enumerate(weights) if same)
                assert same*direct == 2*F(1, 2)**bits*grouped
                count += 1
print(count, "fixed target comparisons checked")
