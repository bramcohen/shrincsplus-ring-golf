"""Five actual site prescriptions with four successive matching opportunities."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import prod, perm
from pathlib import Path
import sys

sys.path.insert(0,str(Path("docs/reduction/scripts").resolve()))
import Uniform2754WorkerThreeEarlyRates as rates

B,N=2048,2049
slots=(5,15,25,35,44)
guards=(512,513,1024,1025,1536,1537)
direct=(1025,)*4
release=(5,15,25,35)

@cache
def step(d,x,y):
    n=1<<d
    return Q(B*((n+N-1-(y-n*x)%N)//N),n)

@cache
def fresh(s,y):
    return sum(step(s,x,y) for x in range(1,64))/63

@cache
def expand(guard,ex):
    points=direct+(guard,)
    exact=Counter()
    mass=Counter()
    peaks=[Q(0)]*5
    def visit(i,last,used,p,parts):
        if i==5:
            exact[used]+=p
            for mask,v in parts.items():
                mass[mask,used]+=v
            return
        s,y=slots[i],points[i]
        for l in range(len(last)+1):
            delta=0
            if l==len(last):
                price=fresh(s,y)
                nxt=last+(i,)
            else:
                previous=last[l]
                if previous<0:
                    day=ex[l]
                    if day>=s:
                        continue
                    price=step(s-day,1,y)
                    peaks[i]=max(peaks[i],price-1)
                else:
                    price=step(s-slots[previous],points[previous],y)
                    delta=max(0,price-1)
                    if delta:
                        assert i==previous+1
                nxt=last[:l]+(i,)+last[l+1:]
            if price:
                terms={m:v*(price-delta) for m,v in parts.items()}
                if delta:
                    terms.update({m | (1<<(i-1)):v*delta for m,v in parts.items()})
                visit(i+1,nxt,len(nxt)-len(ex),p*price,terms)
    visit(0,(-1,)*len(ex),0,Q(1),{0:Q(1)})
    assert all(exact[n]==sum(mass[m,n] for m in range(16)) for n in range(6))
    return exact,mass,peaks

for ex in [(),(5,),(35,),release]:
    worst=Q(0)
    crossed=equal=tests=0
    for g in guards:
        exact,mass,peaks=expand(g,ex)
        pts=direct+(g,)
        deltas=[0]+[max(0,step(slots[i]-slots[i-1],pts[i-1],pts[i])-1) for i in range(1,5)]
        for q in range(4,29):
            base=[]
            for i,s in enumerate(slots):
                d=sum(x>=s for x in ex)
                surcharge=sum(max(0,step(s-x,1,pts[i])-1) for x in ex if x<s)
                assert peaks[i]<=surcharge
                base.append(rates.basic(64,q,s)-d+surcharge)
            for m in range(16):
                charge=prod(deltas[i] if ((2*m)>>i) & 1 else base[i] for i in range(5))
                value=sum(v*perm(q-len(ex),n) for (mask,n),v in mass.items() if mask==m)
                assert 0<=value<=charge,(ex,g,q,m,value,charge)
                tests+=1
                if charge:
                    equal+=value==charge
                    if value/charge>worst:
                        worst=value/charge
                        witness=(g,q,m)
            actual=sum(v*perm(q-len(ex),n) for n,v in exact.items())
            whole=prod(x+y for x,y in zip(base,deltas))
            assert actual<=whole
            if actual>prod(base):
                crossed+=1
    print('releases',ex,'tests',tests,'positive ties',equal,'worst slack',float(1-worst),
          'witness',witness,'basic alone fails',crossed)
