"""The fixed-run return charge includes the spent bits and the complete later tail."""
from fractions import Fraction

count = 0
for b, denominator in ((28, 512), (32, 256)):
    for slot in range(4):
        for spent in range(1, 5-slot):
            for end in range(b+slot+spent+9, 46):
                gap = end-b-slot-spent
                choices = (2**gap + 2048)//2049
                mass = Fraction(choices, 2**(46-b-slot))
                assert mass <= Fraction(1, 2**spent*denominator*2**(46-end))
                count += 1
print(count, "ordinary return charges checked")
