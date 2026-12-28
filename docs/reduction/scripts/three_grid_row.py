"""Row 10 lower sum using only positive direct service."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb,factorial,floor,perm
import subprocess
from pathlib import Path
import importlib.util
import tempfile

spec = importlib.util.spec_from_file_location("pilot",Path(__file__).with_name("three_grid_pilot.py"))
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
P,H,X,S,m = U.P,U.H,U.X,U.S,U.m
c,density = H.cap,U.density


def roles(s,lag):
    g = P.shapes.near(s)
    out = Counter({0:Q(1<<max(0,g-lag))})
    for x in (Q(6 if s else 0,1024),Q(6,1024),Q(2<<g,512)):
        for n,v in list(out.items()):
            out[n+1] += x*v
    return out


def rates(w,F,b):
    idle = 1-sum(Q(2*c(w<<v),(w-1)<<v) for v in range(F,b))
    key = Q((w<<b)//m-(c(1<<b) if b>=11 else 0),(w-1)<<b)
    key -= sum(4*Q(c(w<<v),(w-1)<<v)*density(b-v) for v in range(F,b-8))
    if b>=20:
        idle = min(idle,1-20*density(13))
        for u in range(1,b-15):
            x = Q((1<<(b-u))//m,1<<(b-u))
            key = min(key,x-sum(4*density(v-u)*density(b-v) for v in range(u+9,b-8)))
    return idle,max(0,key)


def sample(st,w,F,t,f,q):
    lost = c(1<<t)+sum(2*c(w<<v)*c(1<<(t-v)) for v in range(F,f))
    blank = Q(max(0,(w<<t)//m-lost),(w-1)<<t)
    old = Q((1<<(t-f))//m,1<<(t-f))
    out = Counter()
    for (l,u,h,*z),p in st.items():
        assert not h
        for v in product(*(range(min(3,x)+1) for x in (u,*z))):
            if sum(v)!=3:
                continue
            ways = comb(u,v[0])
            for x,y in zip(z,v[1:]):
                ways *= comb(x,y)
            key = (l,u-v[0],0,*(x-y for x,y in zip(z,v[1:])))
            out[key] += p*Q(ways,comb(q,3))*blank**v[0]*old**(3-v[0])
    return out


def delayed(u,z):
    for a in range(u+1):
        yield a,u+z[0]-a,z[1],z[2],comb(u,a)


def prefix(j,index,row=10,entries=delayed,ages=None,limit=None,restart=0,shared=None):
    if limit is not None:
        assert ages is None and entries is delayed and 0 < limit <= 11
    if ages is not None:
        assert (j,index,row)==(27,0,10) and ages in ('all','omit4')
    assert 0<=restart<=3-j%4
    extra = int(bool(restart and P.shapes.needed(row+4,j,restart)))
    q = row+4-extra
    w,F,t,b = 16<<index,7-index,j+1,4*(j//4+1)
    f = max(0,4*((t-13)//4))
    last = min(F+3,j)
    keep = 1-sum(Q(2*c(w<<v)*(m*c(w<<v)-(w<<v)),w<<v) for v in range(F,last+1))
    n = q if f else q-3
    if not f:
        marker = Q((w<<t)//m,w<<t)
        if F<=t<=F+3:
            marker = Q(c(w<<t),w<<t)
            keep -= Q(12*c(w<<t)*(m*c(w<<t)-(w<<t)),w<<t)
        keep *= marker**3
    if keep<=0:
        return {}
    def first(v):
        if v<F:
            return 0
        n = w<<v
        available = (c(n) if v<=last else n//m)-(c(1<<v) if v>=11 else 0)
        loss = sum(2*c(w<<r)*c(1<<(v-r)) for r in range(F,v-9))
        p = Q(max(0,available-loss),(w-1)<<v)
        if v>=19:
            r = v-(4 if v<23 else 8)
            p = min(p,Q((1<<r)//m,1<<r))
        return p

    def exit_at(v,x):
        r = b-v-1
        active = r <= (9 if ages else 8) and not (ages=='omit4' and r==4)
        return x,x/(512 if r<=3 else 1536) if active else 0,0

    def triples(d):
        starts = [(0,0,Q(1))]+[(1,i,first(d+i-1)/2) for i in range(4)]
        if d+4==b:
            starts.append((2,t-d,Q(1)))
        else:
            yield 2,0,0,(1,0,0)
        for i in range(4):
            v = d+i
            if v!=j and first(v):
                yield 1,1<<i,0,exit_at(v,first(v)/2)
                yield 1,0,1<<i,exit_at(v,first(v)/2)
        for kind,start,p in starts:
            if not p:
                continue
            for end in range(start,5):
                if d+end==j:
                    continue
                x = p/(1<<(min(4,end+1)-start))
                tests = (1<<end)-(1<<start)
                if end==4:
                    yield kind,0,tests,(0,0,x)
                else:
                    yield kind,1<<end,tests,exit_at(d+end,x)

    st = {(l,n-l,0,0,0,0,0):Q(comb(n,l)*(w-1)**(n-l),w**n) for l in range(1,n+1)}
    # The positive restart lengths with an extra share all but the last word.
    start = 0
    if shared is not None:
        assert limit is not None
        key = (j,index,q,limit)
        if key in shared:
            start,st = b-4,shared[key]
    for d in range(start,b,4):
        final = int(d+4==b)
        if final and shared is not None:
            shared[key] = st
        miss = 1<<(j-d) if final else 0
        demand = None
        if final and restart:
            stop = 1<<(j+restart-d)
            demand = (stop-1)^miss
            miss |= stop
        mat = matrix(d,tuple(triples(d)),miss,demand)
        out = Counter()
        # In the pilot the three active counts fit in separate base-16 digits.
        place = 16**((b-d-4)//4) if ages and d>=b-12 else 1
        for (l,u,h,*z),p in st.items():
            for a,ready,old,recent,ways in entries(u,z):
                if limit is not None and l+a>limit:
                    break
                y = p.numerator*ways*S//p.denominator
                for k,r,x in mat[l,a]:
                    if limit is not None and k+h+r>limit:
                        continue
                    assert k+r<=l+a+final
                    out[k,ready,h+place*r,old,recent,z[3],l+a+final-k-r] += y*x//S
        st = {g:Q(p,S) for g,p in out.items() if p}
        if d+4==f:
            st = sample(st,w,F,t,f,q)
    result = Counter()
    idle,key = rates(w,F,b)
    scale = P.rows.weight(row,index)*P.rows.unit_cap(index)*perm(q,3)*keep
    if extra:
        scale *= row+4
    if limit is not None:
        # Only the sum of resting cohorts affects the terminal weight.
        folded = Counter()
        for (l,u,h,*z),p in st.items():
            folded[l,u,h,sum(z)] += p
        st = folded
    for (l,u,h,*z),p in st.items():
        groups = (h%16,h//16%16,h//256) if ages else (h,)
        assert l+u+sum(groups)+sum(z)==q-2
        for a in range((u if limit is None else min(u,limit-l-h))+1):
            weight = scale*p*Q(996,1000)**sum(z)*comb(u,a)*idle**(u-a)*key**a
            if ages:
                for i in range(z[0]+1):
                    result[l,*groups,a+i] += weight*comb(z[0],i)*Q(1,4096)**i
            else:
                result[l,h,a] += weight
    return result


@cache
def matrix(d,paths,miss,demand=None):
    H.triples = lambda _: paths
    H.matrix.cache_clear()
    return H.matrix(d,miss,demand)


def binary(v):
    if not v:
        return 0,0
    assert v>0
    e = v.numerator.bit_length()-v.denominator.bit_length()-52
    x = floor(v*Q(2)**(-e))
    assert 0<x<2**53 and e>=-1022
    return x,e


def init(worker,N):
    send = worker.stdin
    print(N,file=send)
    for name in ("second","middle","last"):
        rows = Counter()
        for k in range(N+1):
            for a in range(N+1-k):
                for mask,rank in enumerate(X.ranks(name,k,a)):
                    d = mask.bit_count()
                    if k+a+d<=N:
                        for i,x in enumerate(rank):
                            if x:
                                rows[i,k,a,d] += x
        print(len(rows),file=send)
        for z,v in rows.items():
            print(*z,*binary(v),file=send)
    for i in range(N+1):
        for h in range(N-i+1):
            print(*binary(X.S.terminal(i,h)),file=send)


@cache
def colors(g,n):
    out = Counter()
    for d in range(g+n+1):
        for a in range(n+1):
            if d+a>g+n:
                continue
            w = sum(Q(comb(g,u)*comb(n,d-u)*comb(n-d+u,a),3**u)
                    for u in range(max(0,d-n),min(d,g)+1))
            p = w*Q(factorial(g+n),comb(g+n,d)*comb(g+n-d,a))
            if p:
                for y in range(g+n-d-a+1):
                    out[a,y,g+n-d-a-y,d] = p
    return out


def price(worker,N,j,base,s,role_prices=None):
    if role_prices is None:
        role_prices = roles
    b = 4*(j//4+1)
    head = Counter()
    for (k,h,a),x in base.items():
        for g,v in role_prices(s,b-j-1).items():
            if k+h+g+a<=N:
                head[k,h+g,a] += x*v
    W = Counter()
    for (k,g,n),v in head.items():
        for z,p in colors(g,n).items():
            W[k,*z] += p*v
    return forward(worker,b,W)


def forward(worker,b,W):
    print(b,len(W),file=worker.stdin)
    for z,x in W.items():
        print(*z,*binary(x),file=worker.stdin)
    worker.stdin.flush()
    a,e = map(int,worker.stdout.readline().split())
    return a*Q(2)**e


def check(exe):
    # Independent small rational calculation including every source census.
    N = 3
    keys = [z for z in product(range(N+1),repeat=5) if sum(z)<=N]
    W = Counter({z:Q(1,i+1) for i,z in enumerate(keys)})
    with P.M.processor(exe) as worker:
        init(worker,N)
        low = forward(worker,4,W)
    for b in range(4,36,4):
        out = Counter()
        name = "second" if b==4 else "last" if b==32 else "middle"
        for k in range(N+1):
            for a in range(N+1-k):
                for mask,row in enumerate(X.ranks(name,k,a)):
                    d = mask.bit_count()
                    if k+a+d>N:
                        continue
                    for i,A,B,C,D in keys:
                        if i>=len(row) or not row[i]:
                            continue
                        dep = k+a-i
                        costs = [0]*(d+1)
                        for j,u,v in product(range(B+1),range(C+1),range(D+1)):
                            h = j+u+v
                            mult = Q(factorial(h)*comb(B,j)*comb(C,u)*comb(D,v),3**v)
                            x,y = (A+B-j,0) if b==32 else (A,B-j)
                            for r in range(min(h,d)+1):
                                w = mult*Q(comb(dep,h-r),512**r*(256 if b==32 else 512)**(h-r))
                                for count in range(r,d+1):
                                    costs[count] += w*comb(count,r)*W[k,a+count,x,y,C+D-u-v]
                        out[i,A,B,C,D] += row[i]*min(costs)
        W = out
    exact = sum(W[i,0,h,0,0]*X.S.terminal(i,h) for i in range(N+1) for h in range(N-i+1))
    assert 0<low<=exact and exact-low<exact/10**10


def compile_forward(exe):
    src = str(Path(__file__).with_name("three_grid_forward.cpp"))
    subprocess.run(["c++","-O3","-std=c++17","-frounding-math","-ffp-contract=off",
                    src,"-o",exe],check=True)


if __name__=="__main__":
    N = 10
    for lag in range(4):
        for s in range(3):
            H.D.validate(27-lag,s)
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"w")
        fw = str(Path(tmp)/"forward")
        P.M.compile_words(exe)
        compile_forward(fw)
        check(fw)
        with P.M.processor(exe) as H.worker,P.M.processor(fw) as worker:
            init(worker,N)
            total = book = 0
            for j in range(3,28):
                for index in range(3):
                    if P.shapes.active(j,index):
                        base = prefix(j,index)
                        assert P.shapes.fraction_s(14,j,(0,None))==1
                        x = sum(price(worker,N,j,base,s) for s in range(3)
                                if P.shapes.eligible_s(14,j,s,index,(0,None)))
                        total += x
                        y = P.rows.read_interior(P.rows.WORD[10],j,index)
                        book += y
                        print(j,index,floor(x*2**32),y,float(total),flush=True)
            print("total",floor(total*2**32),float(total),book)
