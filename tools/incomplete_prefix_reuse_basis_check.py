"""Expand the old-helper recurrence in unit degree prices."""
from fractions import Fraction as F


def reuse(ys, r, leaf):
    if not ys:
        return leaf(r)
    same = reuse(ys[1:], r, leaf)
    return same if not r else same+F(ys[0]+1, 64)*reuse(ys[1:], r-1, leaf)


count = 0
for q in range(1, 8):
    M = [F(i+1, 32) for i in range(q+1)]
    for d in range(q+1):
        for c in range(q+2):
            ys = list(range(d))
            actual = reuse(ys, c, lambda b: M[d+b] if c <= d+b <= q else F())
            coeffs = [reuse(ys, c, lambda b: F(d+b == e+c)) for e in range(q+1-c)]
            assert actual == sum(a*M[e+c] for e, a in enumerate(coeffs))
            assert all(a >= 0 for a in coeffs)
            count += 1
print(count, "reuse basis comparisons checked")
