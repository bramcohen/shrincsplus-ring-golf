"""Positive replay terms at (27,0) with both departure changes, directed rounding."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import importlib.util
import math
import sys
import tempfile


def module(name):
    spec = importlib.util.spec_from_file_location(name, Path(__file__).with_name(name+".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


C = module("three_grid_combined")
M = module("three_grid_many")
B, D, rows = C.B, C.D, C.rows
MOD = 2049
S = 1 << 240
UPPER = False
SHARP = __name__=="__main__" and sys.argv[1:]==["--restrict"]
IDLE = Q(92578,100000) if SHARP else Q(925,1000)
OFF = Q(9331,10000) if SHARP else Q(93,100)
MARK = Q(936,1000) if SHARP else OFF


def cap(n):
    return (n+MOD-1)//MOD


def pool(t, last):
    # Fixed distant site at t, different owner and no prior start.
    n = 16 << t
    lost = (0 if SHARP and t<=10 else cap(1 << t))+sum(cap(16 << p)*cap(1 << (t-p)) for p in range(9,last+1))
    return Q(n//MOD-lost,n)


def extension(h, y, z):
    # After a final observation the later dates are silent and off axis.
    for x in range(1 << h):
        d = z
        for i in range(h-1,-1,-1):
            a, b = (x >> i)&1, (y >> i)&1
            c = 1-2*b
            d = (2*d+a-b)%MOD
            if d in (0,c%MOD,(c+2*a-1)%MOD) or 2*d%MOD in (c%MOD,3*c%MOD):
                break
        else:
            return 1
    return 0


@cache
def geometry():
    for s in range(3):
        D.validate(27,s)
    for t in (28,29):
        assert pool(t,11)*MOD >= MARK
    for t in range(20,29):
        assert pool(t,t-11)*MOD >= OFF
    lost = sum(Q(cap(16 << p),16 << p) for p in range(9,28))
    assert Q(15,16)-lost-5*Q(cap(16 << 28),16 << 28) >= IDLE
    # Check both possible signs at each departure through date 26.
    for r in range(1,28):
        if r>=10:
            assert 1-5*Q(cap(1 << r),1 << r) >= Q(99,100)
        else:
            for sign in (-1,1):
                for y in range(0,1 << r,2):
                    for x in range(1 << r):
                        d = ((sign << r)+x-y)%MOD
                        assert d not in (0,1,1025,1026)
                        assert (d+1-2*(x&1))%MOD != 1
    scores = []
    for y in range(0,256,2):
        score = Q(2)
        for h in range(1,8):
            c = 1-2*((y >> h)&1)
            score += sum(Q(extension(h,y,c*z),1 << h) for z in (1025,1026))
            score += Q(extension(h,y,c*2),2 << h)
        scores.append(score)
    assert sum(scores)/128 == Q(255,64)
    return Counter(scores)


def triples(d):
    yield 2,0,0,(1,0,0)
    for p in range(5):
        if p==4:
            start,beta,kind = 0,Q(1),0
        else:
            if d+p<9:
                continue
            t = d+p-1
            start,beta,kind = p,pool(t,t-11)/2,1
            if UPPER:
                beta = Q(cap(16 << t)-(1 << t)//MOD,32 << t)
            assert beta>=0
        for r in range(start,5):
            if d+r==27:
                continue
            x = beta/(1 << (min(4,r+1)-start))
            test = (1 << r)-(1 << start)
            if r==4:
                yield kind,0,test,(0,0,x)
            else:
                idle = Q(99,100)
                if SHARP:
                    n = 1 << (27-d-r)
                    idle = 1 if d+r>=18 else 1-5*Q(cap(n),n)
                yield kind,1 << r,test,(x if UPPER else x*idle,x/512 if d+r>=24 else 0,0)


def atoms(d,miss=None,demand=None):
    paths = list(triples(d))
    den = math.lcm(*(x.denominator for *_,v in paths for x in v))
    words = B.words(M.U.wordname(d))
    radix = sum(words.values())
    if miss is None:
        miss = 8 if d==24 else 0
    counts = Counter()
    for subset in B.subsets(15^miss if demand is None else demand):
        a = Counter()
        for kind,free,test,vec in paths:
            if not free&(subset|miss):
                for l,x in enumerate(vec):
                    if x:
                        a[3*kind+l,test&(subset|miss)] += int(x*den)
        for x,n in words.items():
            hits = B.hits(M.U.wordname(d),x)
            vals = [0]*9
            for (index,m),y in a.items():
                vals[index] += y*(radix-hits[m])
            counts[tuple(vals)] += n*B.sign(subset)
    return radix,den*radix,[(n,*v) for v,n in counts.items() if n]


@cache
def matrix(d,miss=None,demand=None):
    r,den,data = atoms(d,miss,demand)
    limit = 14 if d<12 else 11
    worker.stdin.write(f"{limit} {len(data)}\n")
    for v in data:
        worker.stdin.write(" ".join(map(str,v))+"\n")
    worker.stdin.flush()
    out = defaultdict(list)
    for line in worker.stdout:
        if line=="end\n":
            return out
        l,a,k,x,mass = map(int,line.split())
        deno = r*den**(l+a+1)
        out[l,a].append((k,x,(mass*S+(deno-1 if UPPER else 0))//deno))
    raise RuntimeError(worker.wait())


@cache
def dp(n,d):
    # Live, unused, active departures.
    if d==0:
        return {(l,n-l,0):Q(math.comb(n,l),16**l) for l in range(1,n+1)}
    m = matrix(d-4)
    out = Counter()
    for (l,u,h),x in dp(n,d-4).items():
        for a in range(u+1):
            y = x*math.comb(u,a)/S
            for k,r,z in m[l,a]:
                if d==12:
                    exited = n-k-u+a
                    for b in range(4):
                        if b<=exited and 3-b<=u-a:
                            ways = math.comb(exited,b)*math.comb(u-a,3-b)
                            prob = Q(ways,math.comb(n,3))*Q(31,32)**b*MARK**(3-b)
                            if UPPER:
                                prob = Q(ways,math.comb(n,3))*Q(33,32)**b*Q(938,1000)**(3-b)
                            out[k,u-a-3+b,0] += y*z*prob
                else:
                    out[k,u-a,h+r] += y*z
    return out


@cache
def bins(n,K):
    total = [Q(0)]*(n+1)
    for A in range(n+1):
        for H in range(n+1-A):
            W = n-A-H
            for i,x in enumerate(D.direct("middle",K,A)):
                for k,y in enumerate(D.direct("last",i,H)):
                    for r in range(K+A-i+1):
                        for s in range(i+H-k+1):
                            ways = math.comb(K+A-i,r)*math.comb(i+H-k,s)*math.perm(W+r+s,r+s)
                            total[A] += x*y*Q(ways,512**r*256**s)*D.terminal(k,2,W+r+s)
    return [p*math.factorial(n) for p in total]


@cache
def colors(n,K,ban=0):
    total = sum(p*Q(math.comb(n-ban,a),math.comb(n,a)) for a,p in enumerate(bins(n,K)))
    if K==1 and not ban:
        assert total==C.colors(n,True,False)
    return total


@cache
def marks():
    out = Counter()
    for s in range(3):
        g = B.shapes.near(s)
        vals = [Q(6 if s else 0,1024),Q(6,1024),Q(2 << g,512)]
        for bits in product((0,1),repeat=3):
            out[sum(bits)] += (1 << g)*math.prod(x**b for x,b in zip(vals,bits))
    return out


@cache
def spectator(a):
    if UPPER:
        assert all((cap(16 << t)-(1 << t)//MOD)*MOD*1000<=938*(16 << t)
                   for t in range(20,30))
    rate = Q(938,1000) if UPPER else OFF
    return sum(n*(rate*score/MOD)**a for score,n in geometry().items())/128


@cache
def price(u,h,K,mode):
    v = Q(0)
    for a in range(min(u,7-h)+1):
        y = math.comb(u,a)*(Q(15,16) if UPPER else IDLE)**(u-a)*spectator(a)
        v += y*sum(x*colors(h+a+g,K,(0,g,g+h,g+h+a)[mode]) for g,x in marks().items())
    return v


def run(mode=0):
    rows.self_check()
    geometry()
    values = []
    for i in range(11):
        q = i+4
        assert all(B.shapes.eligible_s(q,27,s,0,(0,None)) for s in range(3))
        assert B.shapes.fraction_s(q,27,(0,None))==1
        scale = rows.weight(i,0)*rows.unit_cap(0)*math.perm(q,3)/MOD**3
        p = dp(q,28)
        parts = [scale*sum(x*price(u,h,k+1,mode) for (k,u,h),x in p.items() if k==l)
                 for l in range(3)]
        old = rows.triple_cell(i,27,0)
        extra = sum(parts)-old
        residual = extra-sum(rows.debit(i,k) for k in range(3))-Q(rows.RESERVE[i],2**32)
        values.append((old,*parts,sum(parts),residual))
    return values


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/"words")
        M.compile_words(exe)
        with M.processor(exe) as worker:
            modes = range(4 if SHARP else 1)
            lows = [run(mode) for mode in modes]
            UPPER = True
            for fn in (matrix,dp,price,spectator):
                fn.cache_clear()
            highs = [run(mode) for mode in modes]
            if SHARP:
                for i in range(11):
                    pairs = [(lo[i][-1],hi[i][-1]) for lo,hi in zip(lows,highs)]
                    assert all(u<=v for u,v in pairs)
                    print(i,*(f"{float(x):.10g}" for pair in pairs for x in pair))
                sys.exit(0)
            lo,hi = lows[0],highs[0]
            total = 0
            for i,(low,high) in enumerate(zip(lo,hi)):
                assert all(x<=y for x,y in zip(low,high))
                budget = low[-2]-low[-1]
                need = max(0,math.ceil(high[-2]*2**32)-math.floor(budget*2**32))
                total += need
                assert (need>0)==(i>=6)
                assert (low[-1]>0)==(i>=7)
                print(i,*(f"{float(x):.10g}" for x in (*low,high[-2],high[-1])),
                      math.floor(low[-2]*2**32),math.ceil(high[-2]*2**32),need)
            assert total==43917194137
