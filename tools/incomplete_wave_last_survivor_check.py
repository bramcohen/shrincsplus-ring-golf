"""Transport a surviving center's fixed terminal tail through either cut."""
from fractions import Fraction

count = 0
for cut, start in ((28, 0), (28, 4), (32, 0)):
    for i in range(4):
        earlier = 2**(32+i-(cut+start))
        assert earlier * Fraction(1, 2**(46-cut-start)) == Fraction(1, 2**(4-i)) * Fraction(1, 2**10)
        count += 1
print(count, "last-word center transports checked")
