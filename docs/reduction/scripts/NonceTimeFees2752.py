"""Check the capped fee identities against all TopAllowance sheets at 339386afd."""
import subprocess
from collections import Counter
from functools import lru_cache
from math import comb
raw=subprocess.check_output(["git","show","339386afd:data/ht3-allowance.txt"],text=True)
data={}
params={}
for line in raw.splitlines():
    if not line:continue
    if line[0].isalpha():
        name,m,c,l,r=line.split()
        params[name]=(int(m),int(c),l,r)
        data[name]=[]
    else:
        data[name].append(tuple(map(int,line.split())))
S=2**64
x=18447261662779224064
def up(x,y):return x*y//S+1
def power(k,x,n):
    if not k:return S
    r=power(k-1,up(x,x),n//2)
    return r if n%2==0 else up(x,r)
def reads(n,t):return sum(((s+1)//2)*(s//2)<t for s in range(2*n))
def price(name,t):
    if name in ("short","long"):
        z=reads(13+(name=="short"),t)
        return power(6,x,z+reads(5,(z+1)//2)+reads(5,z//2))
    return min(a+b*t for a,b,_ in data[name])
@lru_cache(None)
def toll(m,n,k):
    base=m**n
    below=0
    gap=n*base
    for j in range(k):
        below+=comb(n,j)*(m-1)**max(n-j,0)
        gap-=m*(base-below)
    return max(0,gap)*S//(m*base)+1
def short_toll(m,n,k):
    if not k:return n*S//m+1
    if k>n+1:return toll(m,n,k)
    A=B=0
    C=1
    for j in range(k):
        A=(m-1)*A+C
        B=(m-1)*B+A
        C=C*max(0,n-j)//(j+1)
    base=m**n
    G=(n-k*m)*base+m*B*(m-1)**(n+1-k)
    return max(0,G)*S//(m*base)+1
total=Counter()
for name,(m,c,l,r) in params.items():
    W=[up(S+1,up(power(12,x,i),up(price(l,(i+1)//2),price(r,i//2)))) for i in range(2*c+1)]
    counts=Counter()
    for u,b,a in data[name]:
        assert W[0]<=u and W[0]<=a and b>0
        fees=0
        for i in range(1,2*c+1):
            z=a*m+b*((i+1)//2)*(i//2)
            assert z>=W[i]*m
            k=min(26,(z-W[i]*m)//(m*b))
            counts[i//2 if k<26 else c,k]+=1
            fees+=toll(m,i//2 if k<26 else c,k)
        assert a*S+b*fees<=(u+b)*S
    for (n,k),v in counts.items():
        assert toll(m,n,k)==short_toll(m,n,k)
        if k>n+1:total["fallback"]+=v
        if k==0:total["zero"]+=v
    total["events"]+=sum(counts.values())
    total["cap"]+=counts[c,26]
    total["keys"]+=len(counts)
    total["work"]+=sum(k*v for (n,k),v in counts.items())
    total["shared"]+=sum(k for n,k in counts)
    total["rows"]+=2*c
    print(name,len(data[name]),sum(counts.values()),counts[c,26],len(counts))
print(total,toll.cache_info())
