"""Check weighted union coverage and charges, including zero weights."""
from fractions import Fraction as F
from itertools import product

count = 0
for a, b, x, y in product((0, F(1, 3), F(2, 3), 1, 2), repeat=4):
    if a*(x >= 1)+b*(y >= 1) >= 1:
        assert a*x+b*y >= 1
        count += 1
    assert (a*x)*y+(b*y)*x == a*(x*y)+b*(y*x)
print(count, "weighted unions checked")
