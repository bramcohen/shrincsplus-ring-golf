"""Check name separation and truncation of the suffix entry by total degree."""
from math import perm, factorial
from fractions import Fraction as F

for q in range(4, 29):
    for r in range(q+1):
        def names(h):
            if r <= h <= q:
                return F(factorial(r)*perm(q-r, h-r), 1 << (11*h))
            return F(0)

        by_count = [0]*29
        full = 0
        for i in range(30):
            for j in range(30):
                raw = (i+3)*(j+2)
                full += names(i+j)*raw
                if i+j <= 28:
                    by_count[i+j] += raw
        assert full == sum(names(h)*v for h,v in enumerate(by_count))
        assert all(not names(h) for h in range(q+1, 146))
print("all 425 population and mark pairs")
