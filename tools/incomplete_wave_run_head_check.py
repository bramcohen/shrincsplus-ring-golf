"""Check ordinary head lengths and expected mass for every run and word."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for turns in range(16):
        for i in range(4):
            for d in range(i+1, 5):
                live = min(d+1, 4) - (i+1)
                spent = live + 1
                forced = [1-(turns >> i & 1)] + [int((turns >> j & 1) != (j == d))
                                                     for j in range(i+1, min(d+1, 4))]
                assert len(forced) == spent
                assert (1 << (46-b-i-spent)) * Fraction(1, 2**(46-b-i)) == Fraction(1, 2**spent)
                count += 1
print(count, "join prefixes checked")
