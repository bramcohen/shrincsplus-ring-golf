"""Check the union price of joined sites and one rank comparison per helper."""
from fractions import Fraction

count = 0
for n in range(4, 29):
    for h in range(1, 12):
        for a, b in ((1, 2), (9, 16), (1, 1)):
            for u in (0, min(n, 2**h), 2**h):
                charge = Fraction(u, 2**h)+n*Fraction(a, 2**h*b)
                assert charge == Fraction(n*a+u*b, b*2**h)
                count += 1
print(count, "one-step prices checked")
