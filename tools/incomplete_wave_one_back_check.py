"""Composition with one fixed terminal role scales by its suffix mass."""
from fractions import Fraction

count = 0
for lag in range(10):
    for fee in (Fraction(1, 256), Fraction(1, 512), Fraction(3, 512)):
        for spent in range(5):
            assert (fee * Fraction(1, 2**spent)) * Fraction(1, 2**(10-lag)) == fee / 2**(10-lag+spent)
            count += 1
print(count, "terminal products checked")
