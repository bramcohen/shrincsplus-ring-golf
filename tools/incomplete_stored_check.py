"""Exact finite tests for rational root rounding and monotone upper prices."""
from fractions import Fraction as F
from math import factorial, perm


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

for b in (28, 32, 36, 40, 44):
    offsets = {max(0, t+22-b) for t in range(2, 29)
               if t+14 <= b and (b != 40 or t <= 23)}
    assert offsets == set(range(6 if b == 40 else min(8, 50-b)+1))
    for q in range(4, 29):
        for r in range(q+1):
            for a in offsets:
                def price(h, m):
                    return (a+1)*(1+h+m)

                def names(h):
                    if h < r or h > q:
                        return F(0)
                    return F(factorial(r)*perm(q-r, h-r), 1 << (11*h))

                full = sum(names(h)*price(h, m) for h in range(29) for m in [r])
                stored = sum(names(h)*(price(h, r)+1) for h in range(r, q+1))
                assert full <= stored
print("cut offsets checked")
