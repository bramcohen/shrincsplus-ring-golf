"""Exact finite tests for rational root rounding and monotone upper prices."""
from fractions import Fraction as F


def upper(n, x, scale):
    hi = scale
    while F(hi, scale)**n < x:
        hi *= 2
    lo = -1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if F(mid, scale)**n >= x:
            hi = mid
        else:
            lo = mid
    return F(hi, scale)


count = 0
for scale in (1, 8, 256):
    for n in range(1, 29):
        prev = F(0)
        for x in map(F, range(65)):
            a = x/17
            z = upper(n, a, scale)
            assert prev <= z and a <= z**n
            assert not z or (z-F(1, scale))**n < a
            prev = z
            count += 1
print(count, "root comparisons")
