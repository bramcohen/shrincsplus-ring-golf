"""The later part of a double transfer consists of a marker, an end role or both."""
from fractions import Fraction

count = 0
for marker, term in ((True, False), (False, True), (True, True)):
    for lag in range(10):
        for cost in (Fraction(3, 512), Fraction(3, 256), Fraction(3, 128)):
            fee = (cost if term else 3) if marker else 1
            tail = Fraction(1, 1 << (10-lag)) if term else 1
            assert fee*tail == (cost*tail if marker and term else 3 if marker else tail)
            count += 1
print(count, "late role products checked")
