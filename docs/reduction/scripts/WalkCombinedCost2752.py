"""Resource scenarios for the projected Walk candidate, with no Lean invocation."""
from collections import Counter
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from LowBillDimensions2752 import MAIN,SOURCE,family
from WalkPanelCounts2752 import shape


def tags(n,t,fresh=False):
    if not n:
        return 1
    if fresh:
        return 2
    return 1 if n>=t else (3 if n==1 else 4)


def slots(d):
    return comb(min(5,d)+2,2)+max(0,d-5)


def workload(q,a,b,t):
    out=Counter()
    for k in range(q+1):
        for x in range(q+1-k):
            d=q-k-x
            for fresh in (False,True):
                f=tags(x,t,fresh)
                for y in range((d if fresh else min(a,d))+1):
                    fy=f*tags(y,t,fresh)
                    cap=d-y if fresh else min(b,d-y)
                    keys=fy*sum(tags(z,t,fresh) for z in range(cap+1))
                    if fresh:
                        out["prescribed"]+=21*keys
                        out["freshRow"]+=8*fy
                        out["freshScatter"]+=8*fy*slots(d)
                    else:
                        out["mass"]+=10*keys
                        out["admit"]+=10*keys*slots(d)
                    out["terminalState"]+=keys*(1 if fresh else 2)
                    out["terminalDot"]+=keys*(1 if fresh else 2)*slots(d)*2
    minimum=2 if q<=7 else int(q<=19)
    for c in range(q+1):
        n=q-c
        for x in range(min(a,n)+1):
            for z in range(min(b,n-x)+1):
                f=(1+int(0<x<t))*(1+int(0<z<t))
                w=tags(x,t)*tags(z,t)
                out["rank"]+=(8*f+10*w)*(comb(min(c,5)+2,2)+int(c>=6))
        if c>q-minimum:
            continue
        groups,targets=shape(c,7)
        out["hot"]+=8*targets
        for p in range(min(n-minimum,25)+1):
            rows=n-minimum-p+1
            out["panels"]+=targets*(1+int(p>0))*rows
            out["fees"]+=targets*(1+int(p>0))*comb(rows+1,2)
        for x in range(n+1):
            hotTags=tags(x,t)+tags(x,t,True)
            out["join"]+=targets*hotTags*(comb(min(c,5)+2,2)+int(c>=6))*3
    return out


def report(a,b,t):
    total=Counter()
    for q in range(6,29):
        total.update(workload(q,a,b,t))
    us=dict(prescribed=5,freshRow=90,freshScatter=5,mass=10,admit=5,
            terminalState=10,terminalDot=30,rank=30,hot=500,panels=18*30,
            fees=5,join=30)
    print(a,b,t)
    for key,n in sorted(total.items()):
        print(key,n,us[key],2*n*us[key])
    print("loop_us",2*sum(n*us[key] for key,n in total.items()))


if __name__=="__main__":
    family(MAIN,"guards",("Uniform2752WalkGuard",))
    family(SOURCE,"source",("Source",))
    for args in [(5,5,3),(4,4,3),(5,5,5)]:
        report(*args)
