"""A label absent from the first word can start at either snapshot offset."""
from fractions import Fraction

count = 0
for early in (0, 4):
    for late in (0, 4):
        d = 32+late-28-early
        assert d >= 0
        assert (1 << d) * Fraction(1, 2**(18-early)) == Fraction(1, 2**(14-late))
        count += 1
print(count, "snapshot transports checked")
