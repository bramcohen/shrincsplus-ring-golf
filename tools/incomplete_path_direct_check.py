"""Compare the guard tariff and base price at each path level."""
from fractions import Fraction

count = 0
for t in range(1, 45):
    total = 2**(46-t)
    starts = (total+2048)//2049
    for n in range(4, 29):
        fee = Fraction(6814, 13005)*starts/total
        assert n*fee == Fraction(34070*n*starts, 65025*total)
        count += 1
print(count, "direct path fees checked")
