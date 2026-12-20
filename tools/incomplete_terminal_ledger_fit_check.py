"""Check guard fixing and ordinary suffix weights in a single ledger group."""
from fractions import Fraction
from itertools import product
count = 0
for n in range(5):
    for guard in product(range(2), repeat=n):
        variants = list(product(*([0] if flag else range(4) for flag in guard)))
        for repairs in range(3):
            total = Fraction(len(variants), 4**n*2**repairs)
            assert total == Fraction(1, 4**sum(guard)*2**repairs)
            count += len(variants)
print(count, "grouped guard suffixes")
