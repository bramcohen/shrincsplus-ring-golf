"""Early unaligned restarts, direct and two-child service through cut eight."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, partial
from math import ceil, comb, factorial, lcm, perm
from pathlib import Path
import importlib.util
import sys
import tempfile

spec = importlib.util.spec_from_file_location('pairs', Path(__file__).with_name('three_grid_pairs.py'))
U = importlib.util.module_from_spec(spec)
spec.loader.exec_module(U)
B, P, S = U.B, U.P, U.S


def first(index, v):
    if v < 7-index:
        return Q(0)
    w = 16 << index
    return Q(U.H.cap(w << v), (w-1) << v)


def paths(d, j, index):
    # (kind, alias site, visit mask, send mask, survives, mass).
    # The three input factors are live, arriving and carrier.
    starts = [(0, 0, Q(1))]
    if d == 4:
        starts.append((2, j+1-d, Q(1)))
        for r in range(4):
            v = d+r
            p = first(index, v)/2
            if p:
                yield 1, v, 1 << r, 0, 0, p
                yield 1, v, 0, 1 << r, 0, p
                if v <= j:
                    yield 3, v, 0, 0, 0, p
                if v == 7:
                    yield 1, v, 0, 0, 1, p
            a = first(index, v-1)/2
            if a:
                starts.append((1, r, a))
    for kind, start, p in starts:
        for end in range(start, 5):
            mass = p/(1 << (min(4, end+1)-start))
            visit = 0 if end == 4 else 1 << end
            yield kind, d+start-1, visit, (1 << end)-(1 << start), int(end == 4), mass
    if d == 0:
        yield 2, -1, 0, 0, 0, Q(1)


def matrix(worker, d, j, index, e):
    name = U.H.M.U.wordname(d)
    words = B.words(name)
    ranks = [(m, B.hits(name, x)) for x, m in words.items()]
    radix = sum(words.values())
    miss, demand, pair = 0, 15, 0
    if d or j==3:
        miss = 1 << (j-d)
        demand ^= miss
        if e:
            miss |= 1 << (j+e-d)
            demand &= (1 << (j+e-d))-1
        pair = ((1 << (j-d))-1) & ~((1 << (6-index-d))-1)
    rows = list(paths(d, j, index))
    fee = Q(2*13, 1920)
    den = lcm(*(p.denominator for *_, p in rows))*fee.denominator
    counts = Counter()
    for failures in B.subsets(demand):
        for flags in B.subsets(failures & pair):
            sign = B.sign(failures ^ flags)*(1 << ((failures ^ flags) & pair).bit_count())
            weights = Counter()
            for kind, v, free, test, live, p in rows:
                if free & (failures | miss):
                    continue
                factor = int(kind != 3)
                if kind in (1, 3) and v > d and flags & (1 << (v-1-d)):
                    factor += fee
                if factor:
                    index0 = 1 if kind == 3 else kind
                    weights[3*index0+2*live, test & (failures | miss)] += int(den*p*factor)
            for m, hits in ranks:
                values = [0]*9
                for (k, test), weight in weights.items():
                    values[k] += weight*(radix-hits[test])
                counts[tuple(values)] += m*sign
    print(11, len(counts), file=worker.stdin)
    for values, weight in counts.items():
        print(weight, *values, file=worker.stdin)
    worker.stdin.flush()
    mat = defaultdict(list)
    for line in worker.stdout:
        if line == 'end\n':
            return mat
        l, a, k, h, mass = map(int, line.split())
        assert not h
        q = radix*(radix*den)**(l+a+1)
        mat[l, a].append((k, (mass*S+q-1)//q))
    raise RuntimeError(worker.wait())


def prefix(i, index, start, last):
    w, n = 16 << index, i+1
    mid, end = Counter(), Counter()
    for c in range(1, n+1):
        owner = Q(comb(n,c)*(w-1)**(n-c), w**n)
        for l, mass in start[c, 0]:
            mid[l,n-c,c-l] += ceil(owner*mass)
    for (l,u,x), v in mid.items():
        for a in range(u+1):
            for k, mass in last[l,a]:
                end[k,u-a,x,l+a+1-k] += (v*comb(u,a)*mass+S-1)//S
    return end


@cache
def extra(i, j, index, e, release):
    idle = active = Q(0)
    for atom in P.shapes.SHAPES:
        if atom[0] != e or not P.shapes.eligible_s(i+4,j,2,index,atom):
            continue
        assert atom[1] is not None
        grade, _ = atom[1]
        h = j+1+e+grade
        if release:
            if h-release < 9:
                continue
            site = Q(1,512)
        else:
            site = first(index,h)
        p = site*P.shapes.fraction_s(i+4,j,atom)
        idle += p
        active += p*Q(3 << grade,1024)
    return idle, active


def settle(i, j, index, ends, T, mode):
    # Here b-t >= 1 and the carrier cancels the near idle power.
    G = Counter()
    for s in range(3):
        if not P.shapes.eligible_s(i+4,j,s,index,(0,None)):
            continue
        g = P.shapes.near(s)
        part = Counter({0:Q(1)})
        far, middle = (4,2) if mode>=1 else (6,6)
        for fee in (Q(far if s else 2,1024), Q(middle,1024), Q((1 if mode>=2 else 2)<<g,512)):
            for m, v in list(part.items()):
                part[m+1] += v*fee
        G.update(part)
    old = first(index,8)+sum(first(index,v) for v in range(7-index,8))/512

    @cache
    def full(k,a,b,c,d):
        total = 0
        for m,v in G.items():
            for t in range(m+1):
                for y in range(m-t+1):
                    z = m-t-y
                    ways = comb(m,t)*comb(m-t,y)*factorial(a)*factorial(b+t)*factorial(c+y)*factorial(d+z)
                    total += v*Q(ways,3**z)*T.get((k,a,b+t,c+y,d+z),0)
        return ceil(total*S)

    @cache
    def value(k,u,x,g,a,b,c,d):
        if not (u+x+g):
            return full(k,a,b,c,d)
        def more(l,r,s,t):
            return value(k,u-int(u>0),x-int(not u and x>0),g-int(not (u or x)),a+l,b+r,c+s,d+t)
        aa = more(1,0,0,0) if u or x else 0
        bb, cc, dd = more(0,1,0,0), more(0,0,1,0), more(0,0,0,1)
        if u:
            active = ceil(old*(aa+bb+cc+dd))
        elif x:
            active = (3*(aa+bb)+cc+dd+1535)//1536
        else:
            active = (3*(bb+cc)+dd+1535)//1536
        return more(0,0,0,0)+active

    def close(e,k,u,x,g):
        if not e:
            return value(k,u,x,g,0,0,0,0)
        amount = 0
        for count,release,uu,xx,gg in ((u,0,u-1,x,g),(x,1,u,x-1,g),(g,5,u,x,g-1)):
            if not count:
                continue
            idle, paid = extra(i,j,index,e,release)
            def v(a,b,c,d):
                return value(k,uu,xx,gg,a,b,c,d)
            amount += count*(idle*v(0,0,0,0)+paid*(v(1,0,0,0)+v(0,1,0,0)+v(0,0,1,0)+Q(v(0,0,0,1),3)))
        return ceil(amount)
    scale = Q(P.rows.weight(i,index)*P.rows.unit_cap(index)*perm(i+4,3), S*S*2048**3)
    return [scale*sum(v*close(e,*key) for key,v in end.items()) for e,end in enumerate(ends)]


CELLS = [(j,k) for j in (6,5,4) for k in range(3) if P.shapes.active(j,k)]


def matrices(worker):
    start = matrix(worker, 0, 6, 1, 0)
    return start, {(j,k): [matrix(worker,4,j,k,e) for e in range(8-j)] for j,k in CELLS}


def suffix(i):
    X,L = U.R.X,U.R.U.L
    half = partial(X.supply, slotter=partial(L.chosen, u=Q(1,2)))
    for b,T in X.tables(i+5,8,half):
        if b == 8:
            return T


def report(i, start, mats, T):
    assert 0 <= i <= 10
    for j,k in CELLS:
        end = [prefix(i,k,start,m) for m in mats[j,k]]
        book = P.rows.read_interior(P.rows.WORD[i],j,k)/2**32
        before = settle(i,j,k,end,T,0)
        after = settle(i,j,k,end,T,2)
        print(i,j,16<<k,book,float(sum(before)),float(sum(after)),*map(float,after),flush=True)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'words')
        P.M.compile_words(exe)
        with P.M.processor(exe) as worker:
            start, mats = matrices(worker)
    for i in (list(map(int, sys.argv[1:])) or [6]):
        report(i, start, mats, suffix(i))
