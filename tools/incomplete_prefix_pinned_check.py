"""Verify that old-helper rates specialize correctly to zero and short windows."""
from fractions import Fraction as F

count = 0
for n in range(21):
    full, rest = divmod(1 << n, 2049)
    for distance in range(2049):
        rate = F(full+(distance < rest), 1 << n)
        assert 0 <= rate <= F(1, 1 << min(n, 11))
        if n <= 11:
            assert rate == (F(1, 1 << n) if distance < 1 << n else 0)
        count += 1
print(count, "pinned rates checked")
