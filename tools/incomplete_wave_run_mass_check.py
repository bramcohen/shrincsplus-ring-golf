"""Each specified ordinary run gets the mass of its forced bits."""
from fractions import Fraction

count = 0
for cut in (28, 32):
    for slot in range(4):
        for spent in range(1, 5-slot):
            tails = 1 << (46-cut-slot-spent)
            earlier = 1 << slot
            assert tails * earlier * Fraction(1, 2**(46-cut)) == Fraction(1, 2**spent)
            count += 1
print(count, "ordinary masses checked")
