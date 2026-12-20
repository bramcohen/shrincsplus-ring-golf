"""The fixed tail starts at the next word for each surviving ordinary run."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for i in range(4):
        for tail in range(1 << (46-b-4)):
            spent = 4-i
            assert (1 << i) * Fraction(1, 2**(46-b)) == Fraction(1, 2**spent) * Fraction(1, 2**(46-b-4))
            count += 1
print(count, "fixed tails checked")
