"""Exact arithmetic bounds on prefix exceptions for the direct-grant route.
Run in trade2755. No dependence on generated suffix prices, terminal tables or Lean.
"""
from collections import Counter
import csv
from fractions import Fraction as Q
from math import comb,ceil
from pathlib import Path
import sys
W=2049
D=7
A=1<<D
N=W*A
def oneSignal(target):
    # Helper at cut 44-D with uniform residue and D future bits is an integer r<N.
    # At depth a, its residue is (r >> (D-a)) % W.
    masks=[0]*N
    for i in range(1,D+1):
        sib=(target>>(D-i))^1
        for j in range(i,D+3):
            a=min(D,j-1)
            h=j-a
            x=sib<<(j-i)
            for b in range(1<<h):
                pre=((x-b)*pow(1<<h,-1,W))%W
                width=1<<(D-a)
                for start in range(pre*width,N,W*width):
                    for r in range(start,start+width):masks[r]|=1<<(i-1)
    bins=Counter(masks)
    z=[bins[k]for k in range(A)]
    for i in range(D):
        for k in range(A):
            if (k>>i)&1:z[k]+=z[k^(1<<i)]
    assert z[-1]==N and min(z)>=0 and max(z)==N
    # Inclusion-exclusion over the rays still missed by every label.
    return sum((-1)**s.bit_count()*z[A-1-s]**53 for s in range(A))
P=[oneSignal(d) for d in range(A)]
assert min(P)>=0
raw=Q(max(P),N**53)
L=1<<(44-D-12)
factor=Q(W*((L+W-1)//W),L)**53
assert raw*factor < Q(101,100000)
print('worst direction',P.index(max(P)),'uniform',float(raw),'adjusted',float(raw*factor))
# All fees are the exact weights for individual loads, in micro-G.
with open('alias29_high_totals.csv')as f:
    fees={(int(row['width']),int(row['q'])):Q(row['weight'])
          for row in csv.DictReader(f) if row['role']!='endpoint' and int(row['q'])<=53}
assert set(fees)=={(u,q)for u in (16,32,64)for q in range(29,54)}
def qualify(u,e):
    s=e-12
    def f(t):
        a=u<<t
        return Q((a+W-1)//W,a)
    return f(s)+3*sum(f(t) for t in range(s,e) if u<<t>=2048)
def clip(u,q):
    return comb(q,29)*(qualify(u,12)**29*raw*factor+
        sum(qualify(u,e)**29 for e in (16,20,24,28)))
J=2*27*comb(32,4)
H=sum(2*27*(r+1)*(29-k-x)*(r+k+2)for k in range(29)for x in range(29-k)for r in range(29-k-x))
assert J==1941840 and H==661779072
def omitted(q):
    exponent=48 if q<=34 else 43-(q-35)//2 if q<=45 else 39
    # At an incoming state either the whole state or the degree tail is dropped once.
    # At the partial cut include the likelihood ratio for up to 3 selected bits.
    return Q((7+3)*J+21*8*H,10**exponent)
def tick(v):
    return ceil(v*(1<<20))
out=[]
for (u,q),fee in sorted(fees.items()):
    out.append((u,q,tick(fee*clip(u,q)),tick(fee*omitted(q))))
for mx in (45,49,53):
    p=sum(a for u,q,a,b in out if q<=mx)
    h=sum(b for u,q,a,b in out if q<=mx)
    print(mx,'overflow',p,p/2**20,'omitted',h,h/2**20,'both',p+h,(p+h)/2**20)
if len(sys.argv)>1:
    with Path(sys.argv[1]).open('x')as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(('width','q','overflowTicks','omittedTicks'))
        w.writerows(out)
