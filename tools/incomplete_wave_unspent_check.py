"""Check the no-earlier-owner case from the snapshot offset to cut 36."""
from fractions import Fraction

count = 0
for cut in (28, 32):
    for d in (0, 4):
        for lag in range(10):
            gap = 36 + lag - cut - d
            mass = Fraction(1, 2**(46-cut-d))
            assert gap >= 0
            assert 2**gap * mass == Fraction(1, 2**(10-lag))
            count += 1
print(count, "terminal-only cases checked")
