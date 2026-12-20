"""Verify factoring primary and marking bounds with zero mass and empty groups."""
from fractions import Fraction as F
from itertools import product

count = 0
for c, a, b, x, y in product((0, F(1, 7), 1, 2), repeat=5):
    if a <= c and b <= c:
        assert a*x+b*y <= c*(x+y) <= c*(x+y+1)
        count += 1
print(count, "forest term products checked")
