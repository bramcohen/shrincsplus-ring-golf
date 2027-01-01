"""Verify direct ID membership for the retained-front column requests."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ReaderGroupPages2752 as P

def word(g):
    if g<3100:
        return g,1
    page,pos=divmod(g-3100,64)
    z=P.pages[page]
    a=P.field(z,12,pos)
    n=P.field(z,12,pos+1)-a
    return (z>>(12*(65+a)))&((1<<(12*n))-1),n

def member(z,n,t):
    ones=((1<<(12*n))-1)//4095
    low=2047*ones
    high=2048*ones
    x=z^(t*ones)
    return ((((x&low)+low)|x)&high)!=high

seen=0
probes=0
before=0
for col,path,ages in P.keys:
    if ages:
        continue
    t=P.keys[col,path,ages]
    assert t<3100
    seen+=1
    erase=[j for j in path if P.arcs[j][0]>0 and P.arcs[j][1]<128 and P.arcs[j][2]>=3]
    for k in range(1+len(erase)):
        for rm in P.combinations(erase,k):
            label=col,tuple(j for j in path if j not in rm),tuple(sorted(P.arcs[j][2] for j in rm))
            g=P.keys[label]
            z,n=word(g)
            assert member(z,n,t) and t in P.groups[g][1]
            assert not member(z,n,4095)
            probes+=1
            before+=1+P.groups[g][1].index(t)
print(seen,probes,before)
