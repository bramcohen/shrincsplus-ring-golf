"""Check row extraction after weighting the primary histories."""
from fractions import Fraction as F
from itertools import product

count = 0
for a, b, z in product((0, F(1, 5), 1), repeat=3):
    for r in range(5):
        for x in (0, F(1, 25), F(3, 25), F(1, 5)):
            if not x**r:
                continue
            price = (a*x**r+z)/x**r
            other = (b*x**r+z)/x**r
            assert a*a+b*b <= a*price+b*other
            count += 1
print(count, "weighted area quotes checked")
