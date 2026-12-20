"""Check ordinary return factors for every relative slot and spent length."""
from fractions import Fraction

count = 0
for b in (28, 32):
    rate = Fraction(1, 512 if b == 28 else 256)
    for spent in range(1, 5):
        for tail in range(1, 15):
            assert Fraction(1, 2**(spent+9+tail)) <= Fraction(1, 2**spent)*rate*Fraction(1, 2**tail)
            count += 1
print(count, "ordinary return factors checked")
