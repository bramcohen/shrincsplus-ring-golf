"""Test marker prices and interpolation through sums of marked choices."""
from fractions import Fraction as F
from incomplete_terminal_round_check import up


def price(degree, j, power):
    return up(degree, F((2**j - 1)**power)) if j else F(0)


def lift(weights):
    row = [F(1)]
    for w in weights:
        row = [x + w*y for x, y in zip(row+[0], [0]+row)]
    return row


for r in range(2, 29):
    lo, hi = (4, 6) if r < 4 else (6, 7) if r < 8 else (7, 8)
    m = r*(hi-lo)
    k = 8*(r-1) - r*lo
    x = [price(r, j, r-1) for j in range(10)]
    y = [price(8, j, lo) for j in range(10)]
    z = [price(8, j, hi) for j in range(10)]
    for j in range(10):
        assert x[j]**m <= y[j]**(m-k)*z[j]**k, (r, j)
    rows = [list(map(sum, zip(lift(a), lift(a[::-1]), lift(a[1:]+[1])))) for a in (x, y, z)]
    for a, b, c in zip(*rows):
        assert a**m <= b**(m-k)*c**k
print("270 marker prices and 297 coefficient sums passed")

for c in range(29):
    weights = [F(i, 3) for i in range(c)]
    polynomial = lift(weights)
    assert polynomial[0] == lift([0]*c)[0] == 1
    assert len(polynomial) == c + 1
    for r in range(c + 1, 29):
        assert (polynomial + [0]*28)[r] == 0
print("constant and degree checks passed through 28 factors")
