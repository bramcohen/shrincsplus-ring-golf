"""Verify PW offers by common kernel and per-address drop sums."""
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C


def family(j):
    if j in (1,2):
        return 1
    if 5 <= j <= 9:
        return 5
    return j


def make(q,u,quota,stats):
    @cache
    def schedule(b,K,h,w):
        n = q-K-h
        a,c,poly,den = C.selection(u,b,n,w)
        lost = Counter()
        edge = 0
        terms = []
        stats['keys'] += 1
        stats['keyPairs'] += len(poly)*(h+1)
        for t,z in enumerate(poly):
            if not z:
                continue
            for l in range(h+1):
                m,rem = t+l,h-l
                mult = z*comb(h,l)
                if m > 4 or K+h+t > 9:
                    lost[m] += mult*400**l*111**rem
                    continue
                if K+m == 9:
                    assert l == h
                    edge += mult*400**l
                if (t,l)==(1,0):
                    raw = [(0,(n-w)*a*40,c*39),(1,w*a*40,c*39)]
                else:
                    raw = [(2 if l == 1 else 0,mult*40**m*(4**l if l>=2 else 1),den*39**m)]
                bound = 9-K-m
                chord = [(0,bound-rem,bound),(bound,rem,bound)] if 3<=b<=9 and 0<rem<bound else [(rem,1,1)]
                mix = quota[min(q,K+h+w+t)] if b==3 else [(0,1,1)]
                for role,r,s in raw:
                    if r:
                        for older,x,y in chord:
                            for shift,e,f in mix:
                                if e:
                                    terms.append((m,role,older,shift,C.ceildiv(r*x*e<<20,s*y*f)))
        stats['keyTerms'] += len(terms)
        zero = [row for row in terms if row[0]+K<9] if edge else terms
        return tuple(lost.items()),edge,terms,zero,40**n,den*100**h*39**n

    def read(rad,j,k,d,h,w):
        K = k+d
        lost,edge,terms,zero,scale,den = schedule(family(j),K,h,w)
        value = sum(coef*rad.get((j,k,m),0) for m,coef in lost)
        if d==0 and edge:
            value += edge*rad.get((j,k,9-K),0)
        stats['reads'] += len(lost)+int(d==0 and edge!=0)
        pay = C.ceildiv(value*scale*111**(2*d),den*100**(2*d) << (4+12*j))
        return pay,zero if d==0 else terms
    return read


def main():
    stats = Counter()
    digest = sha256()
    for q,u in [(q,16) for q in range(9,28)]+[(q,32) for q in range(12,26)]:
        rad,quota,_ = C.cell_inputs(q,u,C.page(f'Cell{q}_{u}Defs'))
        read = make(q,u,quota,stats)
        for j in range(11 if u==16 else 5):
            for k in range(9):
                for d in range(10-k):
                    for h in range(10-k-d):
                        for w in range(10-k-d-h):
                            if j==0 and (not k or d+h+w) or j==1 and h+w or j==2 and w:
                                continue
                            if j>=4 and w not in (0,9-k-d-h):
                                continue
                            expected = C.offers(q,u,rad,quota,j,k,d,0,h,w)
                            ans = read(rad,j,k,d,h,w)
                            assert expected == ans
                            stats['offers'] += 1
                            stats['pairs'] += (q-k-d-h+1)*(h+1)
                            stats['terms'] += len(ans[1])
                            digest.update((repr((q,u,j,k,d,h,w,*ans))+'\n').encode())
    print(dict(stats),digest.hexdigest())


if __name__=='__main__':
    main()


def bench():
    from time import process_time
    cells = []
    for q,u in [(q,16) for q in range(9,28)]+[(q,32) for q in range(12,26)]:
        rad,quota,_ = C.cell_inputs(q,u,C.page(f'Cell{q}_{u}Defs'))
        cases = [(j,k,d,h,w) for j in range(11 if u==16 else 5)
                 for k in range(9) for d in range(10-k)
                 for h in range(10-k-d) for w in range(10-k-d-h)
                 if not (j==0 and (not k or d+h+w) or j==1 and h+w or j==2 and w
                         or j>=4 and w not in (0,9-k-d-h))]
        cells.append((q,u,rad,quota,cases))
    for use in (False,True,True,False):
        start = process_time()
        total = 0
        for q,u,rad,quota,cases in cells:
            read = make(q,u,quota,Counter())
            for j,k,d,h,w in cases:
                p,t = read(rad,j,k,d,h,w) if use else C.offers(q,u,rad,quota,j,k,d,0,h,w)
                total += p+len(t)
        print(use,round(process_time()-start,4),total%1000000007)


if __name__=='__main__' and '--bench' in sys.argv:
    bench()
