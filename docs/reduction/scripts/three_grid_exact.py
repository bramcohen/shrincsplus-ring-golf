"""Rational rolling for a specified full-band Menu. No binary transfer files."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm
from pathlib import Path
import importlib.util
import re
import subprocess
import sys

spec = importlib.util.spec_from_file_location("stop",Path(__file__).with_name("three_grid_stop.py"))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
D = S.D


@cache
def cap(H):
    assert 5<=H<=29
    source = "Alias29WaveNumbers" if H >= 28 else "Uniform2754OrdinaryGapLimits"
    src = subprocess.check_output(["git","show",f"HEAD:src/{source}.lean"],
                                  cwd=Path(__file__).parent,text=True)
    return int(re.search(rf"def cap{H} : ℕ := (\d+)",src)[1])


def window(H,n,w):
    bound = (cap(H)>>(16*n))&4095
    if n and w<=1024:
        w = min(w,(H+window(H,n-1,2*w))//2)
    return min(w,bound)


def quota(H,b,d,n):
    t = b+d+1
    if t<=34:
        residual = (window(H,35-t,1024)+1)//2
        unit = 2
    else:
        residual = 0 if t==36 else window(H,36-t,512)
        unit = 4
    return max(0,512-residual-H*unit-n*max(0,(2<<d)-unit))


@cache
def atoms(name):
    words = D.B.words(name)
    r = sum(words.values())
    a = [Counter() for _ in range(16)]
    for x,num in words.items():
        hit = D.B.hits(name,x)
        for mask in range(16):
            def clear(i,j):
                return r-hit[mask & ((1<<j)-(1<<i))]
            def aligned(i):
                return (sum(clear(i,j)<<(3-j+i) for j in range(i,4) if not mask>>j&1),
                        clear(i,4)<<i)
            c,s = aligned(0)
            f,g = 0,0
            for i in range(4):
                u,v = aligned(i+1)
                f += 8*(clear(i,i+1)+(0 if mask>>i&1 else r))+u//2
                g += v//2
            a[mask][c,s,f,g] += num
    return r,a


@cache
def ranks(name,k,a):
    # Möbius inversion of failure on a superset into exact holesRow.
    r,groups = atoms(name)
    lane = 1<<640
    den = r*(16*r)**(k+a)
    assert den*6**a < lane
    z = [sum(n*(c+s*lane)**k*(f+g*lane)**a for (c,s,f,g),n in group.items())
         for group in groups]
    for bit in (1,2,4,8):
        for m in range(16):
            if not m&bit:
                z[m] -= z[m|bit]
    out = []
    for p in z:
        row = []
        for i in range(k+a+1):
            p,x = divmod(p,lane)
            assert x<=den*6**a
            row.append(Q(x,den*factorial(a)))
        assert p==0
        out.append(tuple(row))
    assert out[0]==tuple(D.direct(name,k,a))
    assert sum(map(sum,out))==Q(6**a,factorial(a))
    return out


ONE = {(0,0,0):Q(1)}


@cache
def group(b,d,j,m):
    now = j==0 or d+j+2<=4
    idle = 1 if not j else 1+(1<<j)
    reuse = Q(3<<j,1<<min(10,43-b-d)) if j else Q(1,1<<min(9,43-b-d))
    return {(m,m if now else 0,r):idle**(m-r)*reuse**r/(factorial(m-r)*factorial(r))
            for r in range(m+1)}


def add_product(out,x,y):
    for (m,e,r),p in x.items():
        for (n,f,s),q in y.items():
            out[m+n,e+f,r+s] += p*q


@cache
def route(H,b,d,j,g,left):
    if not g:
        return ONE
    cut = 8 if b+d+1<=34 else 7
    c = (1<<(9-j))-(1<<(9-cut))
    if j>=cut or g>H*c or not left:
        return {}
    out = Counter()
    for m in range(min(left,(g+c-1)//c)+1):
        rest = route(H,b,d,j+1,max(0,g-m*c),left-m)
        add_product(out,group(b,d,j,m),rest)
    return out


@cache
def slot(H,b,d,n):
    g = quota(H,b,d,n)
    out = Counter(route(H,b,d,1,g,H-n))
    if g and n<H:
        out.update(group(b,d,0,1))
    return out


@cache
def marks(H,b,mask,n,slotter=slot):
    if not mask:
        return ONE
    d = (mask&-mask).bit_length()-1
    out = Counter()
    for key,p in slotter(H,b,d,n).items():
        add_product(out,{key:p},marks(H,b,mask^(1<<d),n+key[0],slotter))
    return out


def supply(H,b,slotter=slot):
    rows = defaultdict(Counter)
    name = "last" if b==32 else "second" if b==4 else "middle"
    for n in range(H+1):
        for k in range(n+1):
            a = n-k
            for mask,rank in enumerate(ranks(name,k,a)):
                for i,w in enumerate(rank):
                    if w:
                        for (m,e,r),p in marks(H,b,mask,n,slotter).items():
                            rows[i][k,a,m,e,r] += w*p
    return rows


def immediate(H,b):
    rows = defaultdict(Counter)
    for n in range(H+1):
        for k in range(n+1):
            a = n-k
            for i,x in enumerate(S.runs(k,a)):
                rows[i][k,a,0,0,0] = x/factorial(a)
    return rows


def reference(H,b,T,build=supply):
    bins = build(H,b)
    out = Counter()
    for (i,A,B,C,D0),price in T.items():
        if not price:
            continue
        for j in range(B+1):
            for u in range(C+1):
                for v in range(D0+1):
                    h = j+u+v
                    pay = price*Q(factorial(h)*comb(B,j)*comb(C,u)*comb(D0,v),3**v)
                    for (k,a,m,e,r),mass in bins[i].items():
                        if not r<=h<=r+k+a-i:
                            continue
                        state = (k,a+e,m-e+A+(B-j if b==32 else 0),0 if b==32 else B-j,C+D0-u-v)
                        if sum(state)<=H:
                            out[state] += pay*mass*Q(comb(k+a-i,h-r),(256 if b==32 else 512)**(h-r))
    return out



def denominator(xs):
    z = 1
    for p in xs:
        z = lcm(z,p.denominator)
    return z


def roll(H,b,T,build=supply):
    # Clear denominators per block before the two finite sums.
    den = denominator(T.values())
    shifts = Counter()
    for (i,A,B,C,D0),price in T.items():
        if not price:
            continue
        num = price.numerator*(den//price.denominator)
        for u in range(C+1):
            for v in range(D0+1):
                z = num*comb(C,u)*comb(D0,v)*3**(H-v)
                for j in range(B+1):
                    h = j+u+v
                    shifts[i,h,A+(B-j if b==32 else 0),0 if b==32 else B-j,C+D0-u-v] += (
                        z*factorial(h)*comb(B,j))
    by = defaultdict(list)
    for (i,h,x,y,z),pay in shifts.items():
        by[i,h].append((x+y+z,x,y,z,pay))
    for items in by.values():
        items.sort()
    bins = build(H,b)
    scale = denominator(mass for counts in bins.values() for mass in counts.values())
    step = 8 if b==32 else 9
    out = Counter()
    for i,counts in bins.items():
        local = Counter()
        for (k,a,m,e,r),mass in counts.items():
            w = mass.numerator*(scale//mass.denominator)
            for h in range(k+a-i+1):
                if (i,r+h) in by:
                    local[r+h,k,a+e,m-e] += w*comb(k+a-i,h)<<(step*(H-h))
        for (h,k,A,B),price in local.items():
            left = H-k-A-B
            for size,x,y,z,pay in by[i,h]:
                if size>left:
                    break
                out[k,A,B+x,y,z] += price*pay
    total = (den*3**H*scale)<<(step*H)
    return Counter({z:Q(p,total) for z,p in out.items()})


def tables(H,b,build=supply):
    T = {(k,0,h,0,0):S.terminal(k,h) for k in range(H+1) for h in range(H-k+1)}
    for t in range(32,b-1,-4):
        U = roll(H,t,T,build)
        if H==5:
            assert U==reference(H,t,T,build)
        T = U
        yield t,T


def check(T,H):
    assert T[1,0,0,0,0]==D.S.straight(1,0)
    for k in (1,2):
        for a in range(H-k+1):
            assert T[k,a,0,0,0]>=D.bill(k,a,H)>=D.S.straight(k,a)


def emit(H,b,T):
    for k in range(H+1):
        for a in range(H-k+1):
            for u in range(H-k-a+1):
                for v in range(H-k-a-u+1):
                    for w in range(H-k-a-u-v+1):
                        p = T[k,a,u,v,w]
                        print(H,b,k,a,u,v,w,p.numerator,p.denominator,sep=",")


if __name__=="__main__":
    H,b = map(int,sys.argv[1:3])
    assert 5<=H<=15 and b in range(4,33,4)
    build = immediate if "--immediate" in sys.argv else supply
    for n in range(5 if "--all" in sys.argv else H,H+1):
        for t,T in tables(n,b,build):
            if t==28 and build==supply:
                check(T,n)
            if t==b or "--all" in sys.argv:
                emit(n,t,T)
