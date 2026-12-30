"""Check the cold transform on all small clipped and unclipped profiles."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeWalkFees as fees


def badges(n, t):
    return tuple(v for v, tags in ((8, (2, 3)), (4, (1, 2))) if t in tags)[:n]


def choices(n, y, z, ty, tz):
    a, b = badges(y, ty), badges(min(n, z), tz)
    return tuple((n, min(y, n-r), min(z, max(n-y, r)), a[:n-r], b[:r])
                 for r in range(min(len(b), max(0, n-y)), len(b)+1))


@cache
def row(n, y, z, a, b):
    out = Counter({(0, 0): 1})
    factors = ([(1, 1)]*(n-y-z) + [(2, 2)]*(y-len(a)) + [(v, v) for v in a]
               + [(1, 2)]*(z-len(b)) + [(1, v) for v in b])
    assert len(factors) == n
    for left, right in factors:
        new = out.copy()
        for (i, j), weight in out.items():
            new[i+1, j] += left*weight
            new[i, j+1] += right*weight
        out = new
    return out


def transform(n, K):
    A, B, C, D = {}, {}, {}, {}
    for b in range(n+1):
        for d in range(n-b+1):
            A[d, b] = sum(comb(d, i)*K[i, d+b-i] for i in range(d+1))
        for a in range(n-b+1):
            B[a, b] = sum(comb(n-a-b, d-a)*A[d, b] for d in range(a, n-b+1))
        for y in range(n-b+1):
            C[y, b] = sum(comb(y, a)*B[a, b] for a in range(y+1))
    for y in range(n+1):
        for z in range(n-y+1):
            D[y, z] = sum(comb(z, b)*C[y, b] for b in range(z+1))

    @cache
    def price(y, z, a, b):
        if a:
            return ((a[0]-1)*price(y, z, a[1:], b)
                    - (a[0]-2)*price(y-1, z, a[1:], b))
        if b:
            return ((b[0]-1)*price(y, z, a, b[1:])
                    - (b[0]-2)*price(y, z-1, a, b[1:]))
        return D[y, z]
    return price


def profiles(q):
    for y in range(q+1):
        for z in range(q-y+1):
            for ty, tz in product(range(4 if y else 1), range(4 if z else 1)):
                yield y, z, ty, tz


def check():
    counts = Counter()
    digest = sha256()
    exceptions = set()
    for n in range(29):
        for args in profiles(28):
            rows = choices(n, *args)
            counts[len(rows)] += 1
            if len(rows) > 1:
                exceptions.add(rows)
    print(sorted(counts.items()), len(exceptions),
          sum(comb(terms[0][0]+2, 2) for terms in exceptions))
    tests = 0
    for n in range(10):
        K = {(i, j): (17+3*i+5*j)**3 % 1009 for i in range(n+1) for j in range(n-i+1)}
        price = transform(n, K)
        for args in profiles(9):
            result = Counter()
            for spec in choices(n, *args):
                v = row(*spec)
                result |= v
                assert sum(w*K[t] for t, w in v.items()) == price(*spec[1:])
            assert result == fees.cold(n, *args)
            digest.update(repr(sorted(result.items())).encode("ascii"))
            tests += 1
        fees.cold.cache_clear()
        row.cache_clear()
    print(tests, digest.hexdigest())


if __name__ == "__main__":
    check()
