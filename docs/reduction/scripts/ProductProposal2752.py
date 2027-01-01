"""Check all metadata, including rows of the contract bank unused by offers."""
from collections import defaultdict
from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from ProductMerge2752 import b,o,p,rows


def supported(c,j,k,x,y,h,w):
    if min(k,x,y,h,w)<0 or k>8 or k+x+y+h+w>c:
        return False
    if j == 0:
        return k>=1 and x+y+h+w==0
    if j == 1:
        return h+w==0
    if j == 2:
        return w==0
    return j in (3,11) or w==0 or w==c-k-x-y-h


def active(c,j,k,x,y,m,r,z):
    if m>4 or k+m>8 or k+x+y+m+z>c or (m==0 and r):
        return False
    if j == 0:
        return k>=1 and x+y+m+r+z==0
    if j == 1:
        return z+r==0
    if j == 2:
        return r!=1
    return j==10 or z==0 or z==c-k-x-y-m


@cache
def states(c):
    result = [(k,x,y,h,w) for k in range(c+1) for x in range(c-k+1)
              for y in range(c-k-x+1) for h in range(c-k-x-y+1)
              for w in range(c-k-x-y-h+1)]
    assert len(result)==comb(c+5,5)
    return result


@cache
def metadata(c,j,shape):
    contracts=set()
    count=0
    for k,x,y,m,z in states(c):
        for r in range(3):
            if active(c,j,k,x,y,m,r,z):
                contracts.add((k,x,y,m,r,z))
                for a,d,_,_,shifts in edges[shape,r,k,m]:
                    assert supported(c,j+1,k+m-a-d,y+d,a,x,z)
                    assert all(0<=s<20 for s,_ in shifts)
                    count+=1
    return contracts,count


def check(q,u):
    c=min(q,9)
    nc=ne=ns=nt=used=0
    dummy=defaultdict(int)
    @cache
    def offers(j,k,xy,h,w):
        return p.offers(q,u,j,k,xy,0,h,w,dummy)[1]
    for j in range(11):
        contracts,n=metadata(c,j,p.block(j,u)[0])
        depth=(14 if c<=7 else 15) if j==3 else (12 if c<=8 else 13)
        assert len(states(c))*3*(4 if j==3 else 1)<=2**depth
        nc+=len(contracts)
        ne+=n
        seen=set()
        for k,x,y,h,w in states(c):
            if not supported(c,j,k,x,y,h,w):
                continue
            ns+=1
            for m,r,z,s,wt in offers(j,k,x+y,h,w):
                assert (k,x,y,m,r,z) in contracts
                assert 0<=s<(4 if j==3 else 1)
                seen.add((k,x,y,m,r,z,s))
                nt+=1
        used+=len(seen)
    offers.cache_clear()
    return ns,nt,used,nc,ne


if len(sys.argv)==2:
    data=Path(sys.argv[1]).read_bytes()
    assert sha256(data).hexdigest()=='8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056'
    raw={}
    for line in data.splitlines():
        v=list(map(int,line.split()))
        raw[tuple(v[:6])]=v[6:]
    assert rows.serialized(raw)==data
else:
    raw=rows.generate()[1]
edges=b.pack_rank_edges(raw)
result=[]
for q,u in sorted(o.PRODUCT):
    result.append(check(q,u))
    print(q,u,*result[-1],flush=True)
print('total',*map(sum,zip(*result)))
