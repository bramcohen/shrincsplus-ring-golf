"""Check nonnegative marked charges with zero and positive helper mass."""
from fractions import Fraction as F
from itertools import product

count = 0
for target, mass, rate, weight, mark in product((F(0), F(1, 7), F(1)), repeat=5):
    for shrink in (0, F(4, 5), 1):
        held = shrink*mass*rate
        assert weight*target*held*mark <= target*mass*weight*rate*mark
        count += 1
print(count, "marked price comparisons checked")
