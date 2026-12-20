"""Separate the arrival price from the bits spent on each word."""
from fractions import Fraction

count = 0
for lag in range(8):
    for tag in (0, 1):
        for first in range(5):
            for second in range(5):
                price = Fraction((1+tag)*(lag+1), 11)
                direct = price / 2**(first+second)
                assert direct == price / 2**first / 2**second
                count += 1
print(count, "prefix fees")
