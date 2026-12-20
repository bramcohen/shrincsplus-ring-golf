"""Compare both orders of averaging for a target and a helper bucket."""
from fractions import Fraction as F

count = 0
for n in range(1, 15):
    for m in range(1, 13):
        for frame in range(3):
            def event(b, x):
                return F(x%3 == frame and (b+x)%5 < 2)
            a = sum(sum(event(b, x) for x in range(n))/n for b in range(m))/m
            c = sum(sum(event(b, x) for b in range(m))/m for x in range(n))/n
            assert a == c
            count += 1
print(count, "target averaging comparisons checked")
