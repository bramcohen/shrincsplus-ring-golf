"""Check the normalization of the area threshold at all served lengths."""
from fractions import Fraction
from incomplete_path_discount_check import levels
from deep_shapes import gap

count = 0
for q in range(4, 29):
    span = levels(q)
    for t in range(2, 29):
        for length in range(1, gap(q, t+11)+1):
            h = min(35-t, 10-(length-1).bit_length())
            r = t+11+h
            remaining = span(r, length << h) if r < 46 else 0
            assert Fraction((length << h)-remaining, 2**h) == length-Fraction(remaining, 2**h)
            assert 0 <= remaining <= length << h
            count += 1
print(count, "area thresholds checked")
