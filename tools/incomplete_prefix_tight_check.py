"""Test clipped alias payments over all admissible returns."""
from fractions import Fraction as F

count = 0
for i in range(10):
    charge = F(1,2**(10-i))
    source = max(1,24*charge)
    for dist in range(2**(9-i)):
        alias = min(F(1,2**(1+dist.bit_length())), F(1,24))
        assert charge <= source*alias
        count += 1
print(count, "clipped alias comparisons checked")
