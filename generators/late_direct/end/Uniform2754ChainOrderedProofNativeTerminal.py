"""Exact terminal coefficients for the low-load invoice."""
from pathlib import Path
from collections import defaultdict
from functools import cache
from fractions import Fraction as F
from math import comb,factorial
import re

@cache
def moments():
    from collections import Counter
    from itertools import product
    import json
    c,total,radix=json.loads(Path('UniformSum.json').read_text())['middle'][7]
    caps=(c,)*4
    weights=[(i+1)*radix//315-i*radix//315 for i in range(315)]
    words=[w for w in product(*(range(c+1)for c in caps)) if sum(w)==total]
    assert len(words)==len(weights)==315
    out=[Counter() for _ in range(5)]
    for target,weight in zip(words,weights):
        f=[0]*16
        for w,v in zip(words,weights):
            f[sum((u<t)<<i for i,(u,t) in enumerate(zip(w,target)))]+=int(v)
        for bit in (1,2,4,8):
            for m in range(16):
                if not m&bit:f[m]+=f[m+bit]
        for m in range(16):
            def center(start):
                leave=sum((8>>(r-start))*f[m&((1<<r)-(1<<start))] for r in range(start,4) if not (m>>r)&1)
                stay=(1<<start)*f[m&(16-(1<<start))]
                return leave,stay
            c,d=center(0)
            a=b=0
            for i in range(4):
                l,s=center(i+1)
                a+=(0 if m&(1<<i) else 8*2025)+8*f[m&(1<<i)]+l//2
                b+=s//2
            out[m.bit_count()][c,d,a,b]+=int(weight)
    return out

@cache
def generate(k,j,w):
    width=(2025*32400**k*(6*32400)**j*6).bit_length()
    value=sum(v*(a+(b<<width))**k*(c+(d<<width))**j for (a,b,c,d),v in moments()[w].items())
    assert value>>(width*(k+j+1))==0
    return tuple((value>>(i*width))% (1<<width) for i in range(k+j+1))

slots = generate

bill={(int(i),int(j)):int(v) for i,j,v in re.findall(r'\| (\d+),(\d+) => (\d+)',Path('Alias29PinAllScalar.lean').read_text())}
assert len(bill)==15

def layouts(n):
    return (0,1,1,3,8,27,84)[n] if n<=6 else 4**n*280000//1048576

@cache
def ways(d,n):
    return sum(ways(d-1,i)*layouts(n-i) for i in range(n)) if d else int(n==0)

@cache
def signed(n,d):
    return factorial(n)*sum((-1)**(d-i)*comb(d,i)*ways(i,n) for i in range(d+1))

@cache
def tail(d,i,l):
    return sum(comb(i,a)*comb(l,b)*signed(l-b,d)*v*1020**(4-a-b) for (a,b),v in bill.items() if a<=i and b<=l)

@cache
def second(z,i,l):
    return sum(comb(l,j)*32400**(l-j)*sum(v*tail(z+d,a,l-j)
               for d in range(5) for a,v in enumerate(slots(i,j,d)) if v)
               for j in range(l+1))

@cache
def full(k,h):
    return sum(comb(h,j)*sum(v*32400**(k+h-a)*second(d,a,h-j)
               for d in range(5) for a,v in enumerate(slots(k,j,d)) if v)
               for j in range(h+1))

@cache
def end(s,a,b):
    if s==44:return F(bill.get((a,b),0),1020**(1+a+b))
    z=32400**(a+b)*2025
    return F(second(0,a,b),z*1020**5) if s==40 else F(full(a,b),z**2*1020**5)

@cache
def templates(t,m):
    h=min(11,46-t)
    N=1<<h
    # key = left endpoint bound, right endpoint bound, last generation, fee degree
    states={(-1,0,0,0):1}
    for u in range(m):
        nxt=defaultdict(int)
        for (l,r,_,q),v in states.items():
            for i in range(min(h,m-1)):
                d=1<<(h-i-1)
                x=(r+d)//(2*d)
                left,right=max(0,(2*x-1)*d),min(N,(2*x+1)*d)
                if l<left<=r<right:
                    nxt[r,right,i,q]+=v
                    if t<=36:
                        age=min(44-t,9+int(u>0))
                        fee=F(1,1<<max(0,age-i-int(u+1==m)))
                        nxt[r,right,i,q+1]+=fee*v
        states=nxt
    out=defaultdict(int)
    for (_,r,g,q),v in states.items():
        if r==N:out[g,q]+=v
    return out

@cache
def coefficient(t,m,a,b):
    assert a+b+m<=28
    z=F(0)
    for (g,q),v in templates(t,m).items():
        if t<=36:
            D=1<<(36-t)
            price=F(1<<max(0,t+g-36),2 if t==36 and g>0 else 1)
            z+=v*price*(end(36,a+1,b+q)+(D-1)*(end(36,a,b+q)+end(36,a,b+q+1)/256))/D
        elif t<=40:
            D=1<<(40-t)
            off=0 if t==40 else F(D-1,D) if g==0 else 1
            z+=v*(off*end(40,a,b)+F(1<<g,D)*end(40,a+1,b))
        else:
            z+=v*(2 if m>=11 else 1)*(end(44,a,b)+F(1<<g,1<<(44-t))*end(44,a+1,b))
    assert z>=0
    return factorial(m)*z
