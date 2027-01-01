"""Pilot the exact block law against compressed allowances after the arrival bound."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeInteriorCheap as C
F, W, R = C.F, C.W, C.R

@cache
def profiles(book, support, d):
    return tuple(W.coefficients(book, support, d))

@cache
def field(book, support, d, m, c, h):
    return W.pack([v[m][c][h] for v in profiles(book, support, d)])

@cache
def raw(q, book, sites, force, hi, lo):
    n = W.sizes(book)[0]
    support = sum(1 << i for i,v in enumerate(sites) if v)
    top = n*(16*n)**q*(2*F.B)**q*factorial(q)
    bycell = defaultdict(lambda: [0]*16)
    for c in range(min(q,W.sizes(book)[1])+1):
        for m, terms in enumerate(R.weights(sites,c,force)):
            size = c+m+int(force>=0)
            if size > q:
                break
            for d, j, weight in terms:
                if not weight:
                    continue
                den = n*(16*n)**size*(2*F.B)**j*factorial(j)
                assert not top % den
                for h in range(max(0,size-hi),min(size,W.sizes(book)[2])+1):
                    tag = int(not lo or size-h>lo)
                    fields = field(book,support,d,j,c,h)
                    row = bycell[c,h,tag]
                    mul = (top//den)*weight
                    for i, x in enumerate(fields):
                        row[i] += x*mul
    return top*R.DEN, bycell

def pilot(case):
    u,q,j,e = case.u,case.q,case.j,case.e
    prices = F.P.rates(u,q,e,j,case.triple,cover_price=F.price)
    counts = defaultdict(int)
    peak = {}
    for b in range(11):
        book = min(2,b) if b<8 else 3
        k,l = F.limits(book)
        hi = F.J.cap(u,b,e)
        lo = F.J.cap(u,b,case.previous) if case.previous else 0
        rel = min(4,max(-1,j-4*b))
        quiet = None if b>=9 else (1<<rel if 0<=rel<4 else 0)
        for f in range(1<<min(b,3)) if b<=9 else (0,2,4,6):
            sites = prices.arrivals[f>>1][4*b:4*b+4]
            slots = tuple(x[f] for x in prices.slots[4*b:4*b+4])
            modes = [(-1,0)]
            for i in range(4):
                if j<4*b+i<=j+(2 if case.triple else 6):
                    modes.append((-1,1<<i))
                    if sites[i]:
                        modes.append((i,0))
            for force,free in modes:
                counts['ops'] += 1
                op = F.matrix(book,sites,hi,lo,slots,rel,b>=9,force,free)
                budget = {(c,h,tag):vs[3*tag:3*tag+3] for c,row in enumerate(op)
                          for h,*vs in row for tag in range(2)}
                denom, law = raw(q,book,sites,force,hi,lo)
                fees = tuple(tuple(s.excluding(x) if i!=rel else F.COST
                                   for x in range(q+1)) for i,s in enumerate(slots))
                grouped = defaultdict(lambda:defaultdict(lambda:[0,0]))
                for (c,h,tag),row in law.items():
                    cost = R.masks(fees,rel,c,h)
                    aa,bb = R.split(row,cost,quiet,free)
                    key = min(c,k),min(h,l),tag
                    v = grouped[key][c]
                    scale = 16**(q+max(0,h-l)-max(0,c-k))
                    v[0] += aa*scale
                    v[1] += bb*scale
                for key,cs in grouped.items():
                    a,beta,tail = budget.get(key,(0,0,0))
                    x,y = [max(v[i] for v in cs.values()) for i in range(2)]
                    sx,sy = [sum(v[i] for v in cs.values()) for i in range(2)]
                    assert (sx+sy)*F.MASS <= (a+beta+tail)*denom*16**q
                    assert sx*F.MASS <= (a+tail)*denom*16**q
                    assert sy*F.MASS <= (beta+tail)*denom*16**q
                    if not key[2]: counts["unmarked"] += 1
                    kind = 'tail' if key[0]==k else 'mixed' if tail else 'core'
                    counts[kind] += 1
                    if len(cs)>1: counts['merged'] += 1
                    if len(cs)>1 and x+y>max(sum(v) for v in cs.values()): counts['strict_cross'] += 1
                    for name,p,d in [('left',x,a+tail),('right',y,beta+tail),('sum',x+y,a+beta+tail)]:
                        lhs,rhs = p*F.MASS,d*denom*16**q
                        assert lhs<=rhs,(case,b,f,force,free,key,name,lhs,rhs)
                        if not rhs:
                            counts['zero'] += 1
                            continue
                        label = kind,name
                        val = Fraction(lhs,rhs)
                        if label not in peak or peak[label][0]<val:
                            peak[label] = val,(b,f,force,free,key)
                        if lhs==rhs: counts['equal'] += 1
    print('case',case.i,case.e,dict(counts))
    for label,(ratio,loc) in sorted(peak.items()):
        print(*label,'slack',float(1-ratio),loc)

if __name__ == "__main__":
    for ix,e in [(1988,4),(1810,8),(1637,12)]:
        pilot(C.selected()[ix,e])
