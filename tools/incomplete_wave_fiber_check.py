"""Count all suffix words reaching a fixed site and compare with the return cap."""
from collections import Counter
from fractions import Fraction

count = 0
for m in range(9, 19):
    for start in (0, 1, 2048):
        hist = Counter(((start << m)+v) % 2049 for v in range(1 << m))
        cap = (2**m+2048)//2049
        assert max(hist.values()) <= cap
        assert Fraction(cap, 2**m) <= Fraction(1, 512)
        count += len(hist)
print(count, "return fibers checked")
