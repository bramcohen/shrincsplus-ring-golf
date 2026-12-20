"""Place the projection and late divisor into the cut rate once."""
from fractions import Fraction as F

count = 0
for t in range(2, 29):
    for b in (28, 32, 36, 40, 44):
        if b < t+14 or (b == 40 and t > 23):
            continue
        for q in range(4, 29):
            phase = F(2049, 2048)
            v = [F(r+1, q+1) if r != 1 else F(0) for r in range(q+1)]
            m = [F(q-r+1, 1 << r) for r in range(q+1)]
            def divisor(r):
                return 1 << (max(0, b-(t+22))*max(0, r-1))
            assert phase*sum(x*m[r]/divisor(r) for r,x in enumerate(v)) == sum(
                phase/divisor(r)*x*m[r] for r,x in enumerate(v))
            count += 1
print(count, "cut dot products")
