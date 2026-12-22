"""Evaluate the fixed-width owner rows using the Alias29 integer evaluator."""
import bisect
import sys
from math import isqrt
from pathlib import Path

data = Path(sys.argv[1])
here = Path.cwd()
tables = {2: [], 3: [], 4: []}
for line in (data / "pairlaw.txt").read_text().splitlines():
    b,j,*fields=map(int,line.split())
    assert j==len(tables[b]) and len(fields)==80
    assert all(0<=x<=2**20 for x in fields)
    tables[b].append(sum(x<<(21*i) for i,x in enumerate(fields)))
pairs = {b:rows[2:] for b,rows in tables.items()}
S=2**64
W=2**32
def ceil(x,y):return (x+y-1)//y
def up(a,b):return a*b//S+1
def pw(x,n,upper=True):
    if not n:return S
    r=pw(x,n//2,upper)
    t=r*r//S+upper
    return t*x//S+upper if n%2 else t
def thin(d,L):
    i=0
    while i<L:
        yield i
        i+=1+(i+2)//d
def grid(z,C,A,B,mul):
    assert C<len(A) and C<len(B)
    p,g=[],[]
    t=up(z,z)
    for h in range(2,C*2+1):
        n,m=(h+1)//2,h//2
        p.append(n*m if mul else h)
        g.append(up(up(t,A[n]),B[m]))
        t=up(t,z)
    return p,g
def level(z,b,C,A,B,cap):
    p,g=grid(z,C,A,B,True)
    cs=list(thin(48,len(p)))
    pc=[p[i]for i in cs]
    vs=[S];T=1
    c=2**b
    while len(vs)<=cap:
        X=(T-1)*c
        thr=X+X//8+16*c+{2:401,3:901,4:2026}.get(b,0)
        j=bisect.bisect_right(pc,thr)
        end=cs[j]if j<len(cs)else len(p)
        start=bisect.bisect_right(p,X) if T>80 else 0
        acc,q=0,W
        rows=pairs.get(b,())if T<=80 else ()
        for seq in [range(start,end),cs[j:]]:
            for i in seq:
                d=p[i]-X
                if d>0:
                    v=p[i]*(c-1)
                    h=v*W//(v+d*d)+1
                    if h<q:acc+=g[i]*(q-h);q=h
                if i<len(rows) and i<end:
                    h=((rows[i]>>(21*(T-1)))%(2**21))*4096
                    if h<q:acc+=g[i]*(q-h);q=h
        cost=max(vs[-1],ceil(acc+q*g[-1],W))
        step=max(1,T//200)
        vs.extend([cost]*(T-len(vs)+1))
        T+=step
    return vs
def pu(x,n,f):
 if f==0:
  assert n==0
  return S
 r=pu(x,n//2,f-1)
 t=up(r,r)
 return up(t,x) if n%2 else t
def final(z,b,C,A,B,hit):
    p,g=grid(z,C,A,B,False)
    r=2**b
    if hit:
        T=2**144
        yn=S-(ceil((T-hit)*z,T))
        yu=S-((T-hit)*(z-24)//T)
        E0=ceil(r*r*S*S+yn*yn-r*S*yn,r*r*S)
        D=2*r*S*S
        E1=ceil(S*(D**2+D*yu**2+yu**4),D**2)
    acc,q=0,W
    for i in thin(400,len(p)):
        n,m=(p[i]+1)//2,p[i]//2
        if hit:
            if n>8191:continue
            K=pu(E1,n*m*m,39)
            f=S+(K-S)*(r+m-1)//(r*m)+1
            v=up(pu(E0,n*m,26),f)//W+1
        else:
            if n>min(8191,r):continue
            v=pu(S-S*((2*r*m-m*m)*(r-n))//(2*r**3),n,13)//W+1
        if v<q:acc+=g[i]*(q-v);q=v
    R0=ceil(acc+q*g[-1],W)
    return (yn,yu,E0,E1,R0,ceil(hit*z*R0,T*yn)) if hit else (R0,)
caps=((9667,2319,1183,616,25,5),(9667,2319,1183,162,274,17,5),(9667,2319,1183,162,77,211,15,5))
bits=((7,9,9,8,0,0),(7,9,9,4,8,0,0),(7,9,9,4,4,8,0,0))
def zero(A,n):
 r=pu(z,8,4)
 p,v=grid(r,len(A)-1,A,A,True)
 return [S]+[v[isqrt(4*i-1)-1] for i in range(1,n+1)]
z=18446798701602677395
hit=(2**24//131)*3175861515109864899717998550155069
for i,(C,B) in enumerate(zip(caps,bits)):
 u=i+4
 A=zero(zero([S]*6,C[-2]),C[-3])
 out=[f'''import Alias29SearchCost
namespace Uniform2754.U{u}
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def owners : List Nat := {A}
''']
 prev='owners'
 for j in reversed(range(1,u)):
  A=level(z,B[j],C[j],A,A,C[j-1])
  v=[];t=1
  while t<len(A):
   v.append(A[t]);t+=max(1,t//200)
  out.append(f'def v{j} : List Nat := {v}\ntheorem lev{j} : lev {z} {B[j]} {C[j]} {prev} {prev} v{j} = true ∧ {C[j-1]} < (full 200 v{j}).length := by decide +kernel\n')
  prev=f'(full 200 v{j})'
 data=final(z,B[0],C[0],A,A,hit)
 fee=(30396,33088,42380)[i]+49*(1<<u)-1
 sr=11938438556
 def fits(n):return (data[-1]+2**40+1)*10**10<=pw(z-24,n,False)*sr
 minimum=next(n for n in range(fee-200,fee+100) if fits(n))
 print(u,'original fee',fee,'kernel model',minimum,flush=True)
 assert fits(fee)
 out.append('def J : Jn := ⟨'+','.join(map(str,[B[0],C[0],hit,*data]))+'⟩\n')
 out.append(f'''theorem root : rtU {z-24} {z} J {prev} {prev} = true := by decide +kernel
theorem fee : (J.R + 2^40+1)*10^10 ≤ pwL {z-24} 16 {fee} * {sr} := by decide +kernel
#print axioms root
#print axioms fee
end Uniform2754.U{u}
''')
 (here/f'Uniform2754U{u}.lean').write_text(''.join(out))
