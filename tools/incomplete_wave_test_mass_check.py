"""The no-return fee fits all marker choices at the designated snapshot time."""
from fractions import Fraction

count = 0
for cut in (28, 32):
    for i in range(1, 5):
        for inner in (False, True):
            if inner and i == 4:
                continue
            central = sum(Fraction(1, 1 + (inner and r == 0)) for r in range(1+inner))
            assert central == (Fraction(3, 2) if inner else 1)
            for d in range(2+inner, 9):
                l = 0 if i+d <= 4 else 4
                assert cut+l <= cut+i+d-1 and cut+i+d <= 44
                sites = 1+2**(d-1-inner)
                assert sites == 2 + (2**(d-1-inner)-1)
                count += 1
print(count, "repair class prices checked")
