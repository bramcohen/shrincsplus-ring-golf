"""Count installed offset replay work. No external inputs for the counts."""
from collections import Counter
from math import perm


def cap(q):
    return 6 + (q >= 12) + (q >= 17) + (q >= 24)


def band(q, v, h):
    # Keep j separate on the menu loads.
    if q < 12:
        return h
    if v in (4, 8):
        return h if h <= 5 else 10
    return 0


def counts(start, stop):
    out = Counter()
    keys = set()
    for q in range(start, stop+1):
        seen = set()
        for k in range(cap(q)+1):
            for b in range(cap(q)-k+1):
                for p in range(q-k-b+1):
                    L = q-k-b-p
                    out["panels"] += 15*(k+1)
                    for s in range(k+1):
                        N = s+p
                        R = k+b-s
                        assert q == L+N+R
                        d = N+1
                        out["raw"] += 240*d*(k-s+1)
                        for j in range(k-s+1):
                            x, h = k-j-s, j+b
                            assert x+h == R
                            seen.add((N,h,x))
                            out["supported"] += 240*d*(min(6,h)+1)
                        for v, multiplicity in ((0,14),(4,2)):
                            pairs = {(band(q,v,j+b),c)
                                     for j in range(k-s+1)
                                     for c in range(min(6,j+b)+1)}
                            out["grouped"] += 15*multiplicity*d*len(pairs)
        assert seen == {(n,h,x) for n in range(q+1) for h in range(cap(q)+1)
                        for x in range(min(cap(q),q-n)-h+1)}
        for n,h,x in seen:
            out["warm"] += (n+1)*(min(h,6)+1)
            out["warm_l"] += (n+1)*(min(h,6)+1)*(q-n-h-x+1)
        for n,r in {(n,h+x) for n,h,x in seen}:
            L = q-n-r
            for c in range(min(r,6)+1):
                out["installed"] += n+1
                out["installed_l"] += (n+1)*(L+1)
                for y in range(n+1):
                    keys.add((L,r-c,c,y))
    out["slopes"] = len(keys)
    out["candidates"] = sum(L for L,_,_,_ in keys)
    return dict(out)


def envelope(a):
    rise = max([0]+[(v-a[0])//((1 << i)-1)+1
                    for i,v in enumerate(a) if v > a[0]])
    return max(a[0],rise), rise


def slope(a):
    num, den = 0, 1
    for i in range(1,len(a)):
        u, v = a[i]-a[0], (1 << i)-1
        if num*v < den*u:
            num, den = u, v
    return num, den


def scaled(a, pair, scale):
    u,v = pair
    rise = scale*u//v+1 if u else 0
    return max(scale*a[0], rise), rise


def verify():
    from random import Random
    rng = Random(2752)
    # Test positive, zero and nonmonotone signals, including exact division.
    for L in range(29):
        for a in ([0]*(L+1), [1 << i for i in range(L+1)],
                  [rng.getrandbits(96) for i in range(L+1)]):
            for n in range(29-L):
                scale = 2048**n
                assert scaled(a,slope(a),scale) == envelope([scale*t for t in a]+[0]*n)
    # Independent synthetic fee and panel entries. The paired products
    # exercise the two flags and a nonzero falling factorial.
    for q in range(9,29):
        for k in range(cap(q)+1):
            for b in range(cap(q)-k+1):
                for s in range(k+1):
                    for v in (0,4,8):
                        a = [rng.randrange(99) for _ in range(11)]
                        w = [[(rng.randrange(99),rng.randrange(99)) for c in range(7)]
                             for j in range(k-s+1)]
                        g = [(rng.randrange(99),rng.randrange(99)) for c in range(7)]
                        total = 0
                        coeff = Counter()
                        for j in range(k-s+1):
                            n = band(q,v,j+b)
                            for c in range(min(6,j+b)+1):
                                A,B = w[j][c]
                                x,y = g[c]
                                total += a[n]*perm(k-j,s)*(A*x+B*y)
                                for f in range(2):
                                    coeff[n,c,f] += perm(k-j,s)*w[j][c][f]
                        assert total == sum(a[n]*g[c][f]*t for (n,c,f),t in coeff.items())
    print("Slope and grouped panel checks passed")


def small():
    import sys
    from pathlib import Path
    from fractions import Fraction
    from functools import cache
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import Uniform2754WorkerThreeMoments as moments
    from Uniform2754WorkerThreeFourReceipt import direct_prices
    t = moments.differences(moments.numerators(moments.ROOT,16),16)
    assert t[0,0] == t[0,1] == 0 < t[0,2]
    prices = direct_prices()[0]
    @cache
    def read(c,y,v,n):
        if not n:
            return t[c,y] if c < 6 else moments.DEN*int(y == 0)
        return 2048*read(c,y,v,n-1) + v*read(c,y+1,v,n-1)
    total = 0
    for q in range(3,9):
        r = Fraction(1)
        for c in range(min(q,6)+1):
            for n in range(q-c+1):
                for y in range(2*q-c-n+1):
                    a, b = read(c,y,4,n), read(c,y,8,n)
                    if a:
                        r = max(r,Fraction(b,a))
                    else:
                        assert b == 0
        mult = -(-1000*r.numerator//r.denominator)
        total += (mult*prices[q-1]+999)//1000
        print(q,mult,total,flush=True)
    assert total == 65841676077
    assert sum(prices[8:]) == 953509110094
    print("small allowance",total,"large remaining",1328286096336-total)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for a,b in ((9,11),(12,28),(9,28),(28,28)):
        print(a,b,counts(a,b))
    verify()
    small()
