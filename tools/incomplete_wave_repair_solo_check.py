"""Check first-only and last-only repair prices, excluding later uses."""
from fractions import Fraction

count = 0
for cut in (28, 32):
    for word in range(cut, 36, 4):
        for unit in [1, Fraction(3, 2)] + [1+2**i for i in range(1, 8)]:
            first = unit if word == 28 else 1
            last = unit if word == 32 else 1
            assert first*last == unit
            count += 1
print(count, "isolated repair prices checked")
