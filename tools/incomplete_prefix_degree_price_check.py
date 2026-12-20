"""Compare expanded degree charges with a mixed ceiling for each outline."""
from fractions import Fraction as F


def reuse(ys, n, f):
    if not ys:
        return f(n)
    same = reuse(ys[1:], n, f)
    return same if not n else same + F(ys[0]+1, 64)*reuse(ys[1:], n-1, f)


count = 0
for q in range(1, 7):
    for c in range(q+2):
        for d in range(q+1):
            M = [F(1+i, 128) for i in range(q+1)]
            degrees = range(q+1-c)
            p = F(1, 25)
            premium = max((M[e+c]/p**e for e in degrees), default=F())
            ys = list(range(d))
            charge = reuse(ys, c, lambda b: M[d+b] if c <= d+b <= q else F())
            for bits in range(4):
                price = F(1, 2)**bits
                w = [price*reuse(ys, c, lambda b: F(d+b == e+c)) for e in degrees]
                assert price*charge <= F(d, 1024)*premium+sum(w[e]*M[e+c] for e in degrees)
                count += 1
print(count, "mixed degree comparisons checked")
