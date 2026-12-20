"""Verify multiplication of conditional charges as rational pairs."""
from fractions import Fraction

count = 0
for q in range(4, 29):
    for h in range(1, 12):
        for a, b in ((0, 1), (1, 1), (3, 4)):
            holes = (2**h)//3
            prev = Fraction(7, 15)
            price = (q*Fraction(a, b)+holes)/2**h
            assert price*prev == Fraction((q*a+holes*b)*7, b*2**h*15)
            count += 1
print(count, "conditional charges checked")
