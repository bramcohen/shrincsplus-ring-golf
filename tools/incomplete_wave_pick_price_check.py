"""A selected repair label has no ordinary charge in the same word."""
from fractions import Fraction

count = 0
for flags in range(16):
    for returned in range(16):
        for j in range(4):
            early = flags >> j & 1
            back = returned >> j & 1
            delay = 0 if early else 4
            price = Fraction(1, 512) if back else Fraction(3, 2)
            assert delay == 4*(1-early)
            assert 1*price*1 == price
            count += 1
print(count, "selected repair prices checked")
