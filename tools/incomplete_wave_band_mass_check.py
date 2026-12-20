"""Check grouped charges for nonreturning repair bands at both cuts."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for i in range(1, 5):
        for inner in (0, 1):
            if inner and i == 4:
                continue
            for d in range(2+inner, 9-inner):
                anchor = b + 4*(i+d > 4)
                sites = 1+2**(d-1-inner)
                mass = 0
                for p in range(sites):
                    date = b+i+d-(p in (0, sites-1))
                    assert anchor <= date < 46
                    mass += 2**(date-anchor)*2**(46-date)*Fraction(1, 2**(46-anchor))
                assert mass == sites
                count += 1
print(count, "repair band masses checked")
