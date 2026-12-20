"""Check stopped degree extension, chronological pricing and destination relaxation."""
from fractions import Fraction as Q
from math import factorial, perm, prod
from itertools import combinations
from functools import lru_cache


def candidate(y, j, x, h, z):
    lag = 11+h-j
    first = (1024+x) << lag
    target = (y << h)+1024+z
    residue = (target-first) % 2049
    count = ((1 << lag)+2048-residue)//2049
    bound = Q(int(residue < (1 << lag)), 1 << min(lag, 11))
    assert Q(count, 1 << lag) <= bound
    return bound


def check(n, d, k):
    rates = [Q(a+1, 2048) for a in range(n)]
    def moment(h):
        return factorial(h)*sum(map(prod, combinations(rates, h)))
    p = Q(3, 2048)
    premium = max((moment(i)/p**(i-k) for i in range(k,n+1)), default=0)
    sites = [(h,z) for h in range(4) for z in range((2 << h)+1)]
    rows = [[candidate(7, 10-a, a, h, z) for h,z in sites] for a in range(d)]
    caps = [sum(sorted(r, reverse=True)[:k]) for r in rows]
    chosen = tuple(sorted(range(len(sites)), key=lambda u: -sum(r[u] for r in rows))[:k])
    @lru_cache(None)
    def exact(a, unfilled):
        if a == d:
            return moment(d)*perm(n-d,len(unfilled))*Q(1,2048)**len(unfilled)
        return exact(a+1,unfilled)+sum(rows[a][u]*exact(a+1,tuple(v for v in unfilled if v != u))
                                       for u in unfilled if rows[a][u])
    @lru_cache(None)
    def relaxed(a, r):
        if a == d:
            return moment(d+r) if k <= d+r <= n else 0
        return relaxed(a+1,r)+(caps[a]*relaxed(a+1,r-1) if r else 0)
    assert exact(0,chosen) <= relaxed(0,k) <= premium*prod(p+b for b in caps)


if __name__ == "__main__":
    total = 0
    for n in range(1,9):
        for d in range(n+1):
            for k in range(n+2):
                check(n,d,k)
                total += 1
    print(total, "population/primary/secondary triples")
