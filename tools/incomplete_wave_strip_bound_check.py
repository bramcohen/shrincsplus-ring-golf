"""A short block of consecutive starts stays below the stated dyadic charge."""
from fractions import Fraction

count = 0
for k in range(12):
    for n in range(1, 1+(2049 >> k)):
        for gap in range(k, 19):
            assert Fraction(((n << gap)+2048)//2049, 2**gap) <= Fraction(1, 2**k)
            count += 1
print(count, "interval ceilings checked")
