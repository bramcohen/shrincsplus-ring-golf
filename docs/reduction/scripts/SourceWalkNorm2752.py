"""Check normalized Walk row bounds and the cost of a backward grid."""
from fractions import Fraction
from hashlib import sha256
from math import ceil, comb, perm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeWalkBill2752 import WIDTHS, UPPER, weight, width_price


def rows(flags):
    a = [1]
    for w in flags + [2]*(28-len(flags)):
        a = [x+w*y for x,y in zip(a+[0],[0]+a)]
    out = []
    for n,v in enumerate(a):
        fee = Fraction(v,2048**n)*(1+(n>5))

        def reserve(r):
            p = 8**(n-2*r)*20**r
            thin = 4**(n-2*r)*12**r
            return Fraction(p+thin,8)

        empty = Fraction(8**n+4**n,2)
        # The first bit determines one low pair, the other low bit is free.
        def limit(i,e):
            ans = 0 if i else empty
            for low in [i,i+1]:
                for high in range(3):
                    r = low+high
                    if r and e>=2*low and n-e>=2*high:
                        ans += (comb(2,high)*reserve(r)*perm(e,2*low)
                                *perm(n-e,2*high))
            return ans
        inactive,active = (max(limit(i,e) for e in range(n+1)) for i in (0,1))
        out.append((inactive*fee,active*fee))
    return out


def check():
    digest = sha256()
    for flags,lim in [([8,5,4,3],Fraction(5,4)),([8,8,4,4],Fraction(5,4))]:
        data = rows(flags)
        totals = [sum(col) for col in zip(*data)]
        assert totals[0] < lim and totals[1] < Fraction(1,170)
        assert max(sum(col) for col in zip(*data[6:])) < Fraction(1,180000)
        for pair in data:
            digest.update(f"{pair[0]} {pair[1]}\n".encode("ascii"))
        print(flags,*map(float,totals),[float(sum(t)) for t in zip(*data[6:])])
    bound = Fraction(5,4)
    K = sum((7-j)*bound**j for j in range(7))
    errors = []
    for q in range(6,29):
        for u,pair in zip(WIDTHS,UPPER[q],strict=True):
            v = weight(u,q)
            assert v < 2**127
            err = K * v * 8 * comb(q+4,4) / 2**184
            ticks = width_price(q,u,pair)
            budget = Fraction(ceil(ticks)-ticks,10**9)
            assert 0 < err < budget
            errors.append((err/budget,q,u,err))
            digest.update(f"{q} {u} {err} {budget}\n".encode("ascii"))
    worst = max(errors)
    print("largest fraction",float(worst[0]),worst[1:3])
    print("total allowance",float(sum(e[-1] for e in errors)))
    print(digest.hexdigest())


if __name__ == "__main__":
    check()
