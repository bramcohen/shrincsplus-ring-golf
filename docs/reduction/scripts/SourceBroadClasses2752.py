"""Audit the broad rank factorization for all nonzero load partitions."""
from hashlib import sha256
from math import perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSixRank as ranks

def lanes(a, e, l, v):
    radius, [(_, f, center, offers)] = ranks.raw(a, True)
    assert f == radius
    lo, hi, prices = offers[v]
    p, q, r, s = (price if i >= 4-a else 0 for i, price in enumerate(prices))
    def d(x, n, j):
        return perm(n, j)*x**max(0, n-j)
    # The three disjoint groups of low demand, then the shared high group.
    low0 = 4*lo**e
    low1 = 2*q*d(lo,e,2)
    low2 = p*(2*d(lo,e,2)+q*d(lo,e,4))
    high0 = 4*hi**l
    high1 = 2*(r+s)*d(hi,l,2)+r*s*d(hi,l,4)
    return (f*low0*high0, f*(low0*high1+low1*(high0+high1)),
            f*low2*(high0+high1))

def check():
    digest = sha256()
    count = 0
    for a in range(1,5):
        for n in range(6,29):
            for l in range(n+1):
                e = n-l
                P, T = (lanes(a, e, l, v) for v in range(2))
                for i in (0,1):
                    g = 1+i
                    z = [0,0, P[g]-T[g], 2*T[g]]
                    if not i:
                        z[:2] = [8*T[0], 4*(P[0]-T[0])]
                    assert min(z) >= 0
                    for h in (0,1):
                        expected = ranks.group(a, 0, e, l, i, h)
                        for j, row in enumerate(expected):
                            assert sum(t << (576*k) for k,t in enumerate(row)) == z[j]
                            digest.update(z[j].to_bytes(72*(n+1), "little"))
                            count += 1
            ranks.group.cache_clear()
    print(count, digest.hexdigest())

if __name__ == "__main__":
    check()
