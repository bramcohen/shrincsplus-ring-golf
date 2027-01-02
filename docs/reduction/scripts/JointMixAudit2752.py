"""First-mode audit using a basis of seven endpoint classes and 128 bit strings."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import Uniform2754WorkerThreeInteriorCheap as C


def branch(z, word):
    if z < 0:
        return 0
    for i in range(z+1):
        if word & (1 << i):
            return i+1
    return 7+z if word & 64 else 0


basis = []
for z in range(-1,6):
    hits = Counter(branch(z,w) for w in range(128))
    basis.append(tuple(hits[i] for i in range(13)))
    print(z, basis[-1])


@cache
def audit(q, triple, first):
    hidden = Counter()
    for r in range(2*q+5):
        row = (C.F.J.S.upper(q,r,first,True) if triple
               else C.T.grid.table(q,False,False)[r][min(first,2)])
        assert len(row) <= (3 if triple else 7)
        counts = tuple(sum(v*b[d] for v,b in zip(row,basis)) for d in range(13))
        assert counts == C.blend(q,r,first,triple) and sum(counts) == 128*sum(row)
        for i in range(first):
            if counts[7+i]:
                hidden[i] += 1
    return tuple(sorted(hidden.items()))


stats = Counter()
for x in C.selected(False).values():
    j = x.j
    start = {16:7,32:6,64:5}[x.u]
    first = max(0,start-j-1)
    hidden = audit(x.q,x.triple,first)
    if hidden:
        stats['bands with some unsupported positive upper coefficient'] += 1
    for z in range(first,2 if x.triple else 6):
        for d,v in enumerate(basis[z+1]):
            if not v:
                continue
            if not d:
                stats['unchanged'] += 1
                continue
            day = j + (d if d<=6 else d-6)
            if d>6:
                assert day >= start
            lag = day//4 - j//4
            assert 0 <= lag <= 2
            stats['free' if d<=6 else 'forced',lag] += 1
            code = d
            for b in range(j//4,11):
                nxt = code if 4*b+4 <= day else 0
                op = code if nxt == 0 else 0
                assert op == (d if b==day//4 else 0)
                code = nxt
            assert code == 0
print(audit.cache_info())
print(dict(stats))
x = C.selected(False)[3672,5]
assert (x.u,x.q,x.j,x.triple)==(16,5,1,False)
p = C.F.P.rates(x.u,x.q,x.e,x.j,x.triple,cover_price=C.F.price)
rate = p.front[0].rate(0,C.F.J.cap(x.u,0,x.e))
assert rate == 6
price = C.blend(5,rate,5,False)[9]
assert price and not p.arrivals[0][4]
print("code 9", price, "day 4", p.arrivals[0][4])
