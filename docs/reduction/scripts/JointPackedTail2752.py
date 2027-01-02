"""Exact folded tail polynomials on the selected plan, without storing matrices."""
from collections import Counter, defaultdict
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeInteriorCheap as C
F = C.F
W = 512
mask = (1<<W)-1
calls = Counter()
for x in C.selected(False).values():
    for b in range(11):
        flags = 1<<min(b,3) if b<=9 else 4
        book = min(b,2) if b<8 else 3
        support = sum(1<<i for i in range(4) if x.u << (4*b+i) > 1024)
        hi = F.J.cap(x.u,b,x.e)
        lo = F.J.cap(x.u,b,x.previous) if x.previous else 0
        calls[book,support,-1,hi,lo] += flags
        for i in range(4):
            if x.j < 4*b+i <= x.j+(2 if x.triple else 6):
                calls[book,support,-1,hi,lo] += flags
                if support>>i & 1:
                    calls[book,support,i,hi,lo] += flags


def cost(key):
    book,support,force,hi,lo = key
    k,l = F.limits(book)
    before,after = F.W.sizes(book)[1:]
    forced = int(force>=0)
    rows = F.tail(*key)
    plain = Counter()
    packed = defaultdict(Counter)
    for a,h,t,terms in rows:
        for m,n in terms:
            plain[a,h,t,m] += n
            packed[a][m] += n << (W*(2*h+t))
    # Count ungrouped calls to tailParts, before checking p.
    bits = [1]
    if forced:
        bits = F.step(bits,16-(2<<force),2<<force)
    ungrouped = 0
    for c in range(min(before+1,29)):
        v = bits
        for m in range(15-forced if support else 1):
            if c>=k or m>=5:
                ungrouped += sum(bool(n) and c+m+forced-h<=hi for h,n in enumerate(v[:after+1]))
            z = sum(2<<i for i in range(4) if support>>i & 1)
            v = F.step(v,16*support.bit_count()-z,z)
        bits = F.step(bits,15,1)
    peak = 0
    for maximum in (0,1,128,1024,65535):
        for a,poly in packed.items():
            p = max(0,maximum-32*a)
            value = poly[max(poly)]
            for m in reversed(range(max(poly))):
                value = value*p+poly[m]
            for h in range(l+1):
                for t in range(2):
                    x = sum(plain.get((a,h,t,m),0)*p**m for m in range(15))
                    peak = max(peak,x.bit_length())
                    assert x == (value >> (W*(2*h+t))) & mask
            assert not value >> (W*2*(l+1))
    return peak,Counter(raw=ungrouped,coeffs=len(plain),groups=len(rows),
                        words=sum(map(len,packed.values())),mult=sum(max(v) for v in packed.values()))


assert F.MASS == factorial(14)<<416 and F.MASS.bit_length()<=453
out = Counter()
weighted = Counter()
peak = 0
for k,n in sorted(calls.items()):
    high,stats = cost(k)
    out.update(stats)
    weighted.update({s:m*n for s,m in stats.items()})
    peak = max(peak,high)
print("keys",len(calls),"matrices",sum(calls.values()),"largest lane bits",peak)
print("once",dict(out))
print("per matrix",dict(weighted))
