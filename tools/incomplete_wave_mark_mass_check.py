"""Bound free prefixes and suffixes at fixed marker sites, including silence."""
from fractions import Fraction

count = 0
for b in (28, 32):
    for j in range(b, b+4):
        for generation in range(9):
            t = j+1+generation
            for anchor in (b, b+4):
                if anchor > t:
                    continue
                for forced in (0, 1):
                    if forced and generation:
                        continue
                    choices = 2**(t-anchor) * 2**(46-t-forced)
                    assert Fraction(choices, 2**(46-anchor)) == Fraction(1, 2**forced)
                    count += 1
print(count, "marker suffix and prefix charges checked")
