"""Same price comparisons with an oversized radix and grouped center powers."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import LateMoments2752 as base
from hashlib import sha256
from collections import Counter
from math import ceil
masks=set()
for name,n,t,pts,center,tariff in base.families():
    index=lambda p:sum(x*10**j for j,x in enumerate(p))
    key=lambda p:(p[-1]<t,*center(*p))
    order=sorted(pts,key=key)
    limit=max(pts.values()).bit_length()
    words=[]
    for j in range(0,len(order),128):
        page=order[j:j+128]
        payload=sum((index(p)+(pts[p]<<14))<<((14+limit)*r) for r,p in enumerate(page))
        tag=len(masks)+1
        w=payload*64+tag
        assert tag<64 and w%(1<<64) not in masks
        masks.add(w%(1<<64))
        words.append(hex(w))
    mass={}
    for w in words:
        v=int(w,16)>>6
        while v:
            v,x=divmod(v,1<<(14+limit))
            p=tuple((x%16384//10**r)%10 for r in range(4))
            assert p not in mass
            mass[p]=x>>14
    assert list(mass)==order and mass==pts
    buckets=Counter(map(key,order))
    raw=sum(c for (_,a,b),c in buckets.items() if a or b)
    reduced=sum(1 for _,a,b in buckets if a or b)
    print(name,len(order),limit,len(buckets),raw,reduced,sum(map(len,words)),sha256(' '.join(words).encode()).hexdigest())
    for s in ([3,2,1] if name=='second' else [0]):
        budgets={(d,i):n*tariff((t,)*4,s,i,d,1,False)*sum((16*n)**k for k in range(29-d))
                 for d in range(29) for i in range(2)}
        width=64*ceil(max(budgets.values()).bit_length()/64)
        R=1<<width
        count=before=after=used=0
        for (d,i),budget in budgets.items():
            assert budget<R
            acc=Counter()
            for p,c in mass.items():
                v=c*tariff(p,s,i,d,R,True)
                inside,a,b=key(p)
                acc[inside,a,b]+=v
                if v and (a or b):
                    before+=28-d
            res=[[0]*(29-d) for _ in range(2)]
            for (inside,a,b),v in acc.items():
                m=res[inside]
                m[0]+=v
                if not v or not (a or b):continue
                C=a+b*R
                after+=28-d
                for k in range(1,len(m)):
                    v*=C
                    m[k]+=v
            def pack(m):
                z=0
                for x in reversed(m):z=(z<<(29*width))+x
                return z
            V,U=map(pack,res)
            base.compare(name,s,d,i,R,[V+U,-U])
            count+=bool(budget)
            used+=budget.bit_length()
        print(s,width,count,used,before,after)
print(base.checks)
