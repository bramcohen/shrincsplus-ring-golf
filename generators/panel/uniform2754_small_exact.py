"""Integer recurrence for the low histograms and scalar root prices."""
from functools import lru_cache
from collections import defaultdict
from math import lcm
import csv
BITS=244
U=1<<BITS
def up(n,d):return (n+d-1)//d

def init(fn):
 global rows,guards
 rows=defaultdict(lambda:defaultdict(int))
 with open(fn) as f:
    for line in f:
        s,k,t,l,a,b,m,flat,*rest=map(int,line.split())
        if s%8 or l:continue
        assert m*2048==flat+sum(rest)
        rows[s//8,k,t][k+t-a-b]+=m
 guards={}
 for row in csv.DictReader(open('pack_join_moments.csv')):
    k=int(row['k']);r=int(row['r'])
    if k<4 and r<4:guards[k,r]=(int(row['firstNumerator']),int(row['firstDenominator']))
 assert len(guards)==16

def shape(u,b):return 0 if not b else u.bit_length()-4 if b==1 else 4 if b<8 else 5
def rate(u,b):
 return (0,1) if b==0 else (u,u-1) if b<=2 else (2*u-1,2*u-2) if b==3 else (32*u-31,32*u-32) if b==4 else (1,1)

@lru_cache(None)
def masses(s,k,m):
 L=min(4,s)
 if m and not L:return (),1
 if k+m<=8:
    N=255 if s<4 else 1445 if s==4 else 2025
    return tuple(sorted(rows[s,k,m].items())),N*(16*N)**k*(32768*N)**m
 p=[1]
 for j in range(k+m):
    hit=1 if j<k else 16-2**(4-L)
    miss=(16 if j<k else 24*L)-hit
    p=[a*miss+b*hit for a,b in zip(p+[0],[0]+p)]
 return tuple(enumerate(p)),16**k*32768**m

def price(s,k,m,T):
 weights,den=masses(s,k,m)
 total=sum(v*T[i]*12321**(k+m-i)*10000**i for i,v in weights)
 return up(total,den*10000**(k+m))

def terminal(k,n):
 if k>=4:return U,0
 D=lcm(*(guards[k,i][1] for i in range(4)))
 v=[a*(D//b) for a,b in (guards[k,i] for i in range(4))]+[D]
 best=(-1,0)
 for j in range(n+1):
    z=v
    for i in range(n):
        a=48 if i<j else 6
        z=[(2048-a)*x+a*y for x,y in zip(z,z[1:]+z[-1:])]
    best=max(best,(up(z[0]*U*100**j,D*2048**n*111**j),j))
 return best

def choose(p,q,z):
 # Each pass moves one ordinary factor to the peak cohort. Horner evaluation
 # uses a common integer denominator q^N, including on the peak side.
 n=len(z)-1
 v=list(z)
 out=[]
 for j in range(n+1):
    w=v
    for i in range(n-j):
        w=[q*x+p*y for x,y in zip(w,w[1:])]
    out.append(up(w[0]*100**j,q**(n-j)*111**j))
    v=[x+4*y for x,y in zip(v,v[1:])]
 return max((a,j) for j,a in enumerate(out))

def solve(q,u):
 T=[];res=[]
 for b in reversed(range(12)):
    vals=[]
    for k in range(q+1):
        if b==11:v,j=terminal(k,q-k)
        else:
            z=[price(shape(u,b),k,m,T) for m in range(q-k+1)]
            v,j=choose(*rate(u,b),z)
        res.append((q,u,b,k,v,j))
        vals.append(v)
    T=vals
 return res
