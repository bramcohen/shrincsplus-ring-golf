"""Exact ceiling-grid checks for both lags at every served guard offset."""
from fractions import Fraction as F


def up(n, x, bits):
    s = 2**bits
    lo, hi = 0, 128*s
    while lo+1 < hi:
        mid = (lo+hi)//2
        if F(mid,s)**n < x:
            lo = mid
        else:
            hi = mid
    assert F(hi-1,s)**n < x <= F(hi,s)**n
    return F(hi,s)


def check(a,r,bits):
    l,b = (4,6) if r<4 else (6,7)
    m,w = r*(b-l),8*(r-1)-r*l

    def node(e):
        return up(8,F(2**(8*a),2**((8-e)*min(2,a))),64)

    def amount(i):
        excess = max(a-i,0)
        loss = min(2,excess)+max(0,i-a)*(r-1)
        return 2**excess * up(r,F(1,2**loss),bits)

    x = max(amount(0),amount(1))
    return x**m <= node(l)**(m-w)*node(b)**w


for bits,expected in ((64,13),(128,0)):
    failed = [(a,r) for a in range(7) for r in (2,3,4) if not check(a,r,bits)]
    assert len(failed) == expected
    print(bits,"bits,",len(failed),"failed out of 21")
