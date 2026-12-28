"""Degree-nine comparison of unaligned restarts under the actual row policy."""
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
L, X = U.R.U.L, U.R.X
LIMIT = 9
CELLS = [(j,k) for j in range(4,27) if j%4 != 3 for k in range(3) if P.shapes.active(j,k)]


def suffix(i):
    def chosen(H,b,d,n):
        return {z:v for z,v in L.chosen(i+5,b,d,n,Q(1,2)).items() if n+z[0] <= H}
    return dict(X.tables(min(i+5,LIMIT),8,partial(X.supply,slotter=chosen)))


@cache
def first(k,v):
    if v < 7-k:
        return Q(0)
    w = 16 << k
    return max(Q(1,2048), Q(U.H.cap(w << v)-(1 << v)//2049, (w-1) << v))


def paths(d, j, k):
    t, b = j+1, 4*(j//4+1)

    def exit(r, p):
        if d < b-8:
            # Optionally select a name from the labels departing now.
            gap = t-(d+r+1)
            rate = 0 if gap < 8 else 1 << max(0,11-max(gap,9))
            return (p, p*rate, 0)
        if d == b-8 and r == 3:
            return (0,p,0)
        return (p,0,0)

    starts = [(0,0,Q(1))]
    if d == b-4:
        starts.append((2,t-d,Q(1)))
    else:
        yield 2,0,0,(1,0,0)
    for r in range(4):
        p = first(k,d+r)/2
        if p:
            yield 1,1 << r,0,exit(r,p)
            yield 1,0,1 << r,exit(r,p)
            if d+r == b-1:
                yield 1,0,0,(0,0,p)
        p = first(k,d+r-1)/2
        if p:
            starts.append((1,r,p))
    for kind,start,p in starts:
        for end in range(start,5):
            x = p/(1 << (min(4,end+1)-start))
            yield kind, 0 if end==4 else 1 << end, (1 << end)-(1 << start), ((0,0,x) if end==4 else exit(end,x))


@cache
def kernel(name, records, miss, demand):
    ranks = B.words(name)
    radix = sum(ranks.values())
    hits = [(n, B.hits(name,x)) for x,n in ranks.items()]
    den = lcm(*(x.denominator for *_,vec in records for x in vec))
    counts = Counter()
    for subset in B.subsets(demand):
        a = Counter()
        for kind,free,test,vec in records:
            if not free & (subset|miss):
                for i,x in enumerate(vec):
                    if x:
                        a[3*kind+i, test & (subset|miss)] += int(x*den)
        for n,row in hits:
            vals = [0]*9
            for (index,mask),weight in a.items():
                vals[index] += weight*(radix-row[mask])
            counts[tuple(vals)] += n*B.sign(subset)
    print(LIMIT, len(counts), file=worker.stdin)
    for vals,n in counts.items():
        print(n,*vals,file=worker.stdin)
    worker.stdin.flush()
    out = defaultdict(list)
    for line in worker.stdout:
        if line == 'end\n':
            return out
        l,a,k,h,mass = map(int,line.split())
        q = radix*(den*radix)**(l+a+1)
        x = (S*mass+q-1)//q
        if x:
            out[l,a].append((k,h,x))
    raise RuntimeError(worker.wait())


def matrices(j,k):
    b = 4*(j//4+1)
    result = []
    for d in range(0,b,4):
        name = U.H.M.U.wordname(d)
        records = tuple(paths(d,j,k))
        if d < b-4:
            result.append(kernel(name,records,0,15))
            continue
        for e in range(b-j):
            miss = 1 << (j-d)
            demand = 15 ^ miss
            if e:
                miss |= 1 << (j+e-d)
                demand &= (1 << (j+e-d))-1
            result.append(kernel(name,records,miss,demand))
    return result


def build():
    global worker
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'words')
        P.M.compile_words(exe)
        with P.M.processor(exe) as worker:
            return {key: matrices(*key) for key in CELLS}


def prefix(i,j,k,mats):
    n, w, b = i+4, 16 << k, 4*(j//4+1)
    f = b-8
    N = n if f else n-3
    st = {(c,N-c,0,0):ceil(Q(S*comb(N,c)*(w-1)**(N-c), w**N))
          for c in range(1,min(LIMIT,N)+1)}
    for d in range(0,f,4):
        out = Counter()
        for (l,u,g,_),v in st.items():
            for a in range(min(u,LIMIT-n+u)+1):
                x = v*comb(u,a)
                for m,r,y in mats[d//4][l,a]:
                    if g+r<=3:
                        out[m,u-a,g+r,l+a-m-r if d+4==f else 0] += (x*y+S-1)//S
        st = out
    mid = Counter()
    for (l,u,g,x),v in st.items():
        if f:
            if u+g<3:
                continue
            pay = Q(comb(u,3-g),comb(n,3))*(2048*max(first(k,j+1),first(k,j+2)))**(3-g)
            v = ceil(v*pay)
            u -= 3-g
        c = n-3-u-l-x
        for a in range(min(u,LIMIT-(n-3-u))+1):
            weight = v*comb(u,a)
            for m,r,y in mats[f//4][l,a]:
                mid[m,u-a,c,x,l+a-m-r,r] += (weight*y+S-1)//S
    for mat in mats[f//4+1:]:
        end = Counter()
        for (l,u,c,x,h,g),v in mid.items():
            for a in range(min(u,LIMIT-(n-3-u))+1):
                weight = v*comb(u,a)
                for m,r,y in mat[l,a]:
                    assert not r
                    end[m,u-a,c,x,h,g+l+a+1-m] += (weight*y+S-1)//S
        yield end


@cache
def bonus(i,j,k,e):
    b = 4*(j//4+1)
    if not e or not P.shapes.needed(i+4,j,e):
        return None
    out = []
    for release in (0,1,b-11,b-7,b-4):
        idle = paid = Q(0)
        for atom in P.shapes.SHAPES:
            if atom[0] != e or not P.shapes.eligible_s(i+4,j,2,k,atom):
                continue
            grade,_ = atom[1]
            h = j+1+e+grade
            if release > 0 and h < release+9:
                continue
            rate = first(k,h) if release==0 else Q(1,512)
            p = rate*P.shapes.fraction_s(i+4,j,atom)
            idle += p
            paid += p*Q(3 << grade,1024)
        out.append((float(idle),float(paid)))
    return out


def role_weights(special,after):
    combined = Counter()
    for s in ([2] if special else range(3)):
        part = Counter({0:1.0})
        far,middle = (4,2) if after else (6,6)
        for fee in ((far if s else 2)/1024,middle/1024,((1 if after else 2)<<P.shapes.near(s))/512):
            for m,v in list(part.items()):
                part[m+1] += v*fee
        combined.update(part)
    return combined


def closing(T,b,k,special):
    weights = [role_weights(special,after) for after in (False,True)]
    unused = float(first(k,b)+sum(first(k,v) for v in range(7-k,b))/512)
    rates = [(unused,)*4, tuple(z/(3*2**20) for z in (1581,1572,1564,1564)),
             (2054/2**20,)+(1030/2**20,)*3, (1/512,1/512,1/1536,1/1536),
             (0,1/512,1/512,1/1536)]

    @cache
    def marked(l,a,p,c,d,m):
        if l+a+p+c+d+m>LIMIT:
            return 0.0
        if m:
            return (marked(l,a,p+1,c,d,m-1)+marked(l,a,p,c+1,d,m-1)
                    +marked(l,a,p,c,d+1,m-1)/3)
        return float(T.get((l,a,p,c,d),0))*factorial(a)*factorial(p)*factorial(c)*factorial(d)

    @cache
    def value(l,counts,a,p,c,d):
        if l+a+p+c+d>LIMIT:
            return 0.0,0.0
        for r in (4,3,2,1,0):
            if counts[r]:
                nxt = list(counts)
                nxt[r] -= 1
                nxt = tuple(nxt)
                pre,post = value(l,nxt,a,p,c,d)
                if l+a+p+c+d==LIMIT:
                    return pre,post
                for fee,z in zip(rates[r],((a+1,p,c,d),(a,p+1,c,d),(a,p,c+1,d),(a,p,c,d+1))):
                    if fee:
                        x,y = value(l,nxt,*z)
                        pre += fee*x
                        post += fee*y
                return pre,post
        return tuple(sum(w[m]*marked(l,a,p,c,d,m) for m in range(4)) for w in weights)

    def charge(i,j,e,end):
        fees = bonus(i,j,k,e)
        pre = post = 0.0
        for (l,*units),amount in end.items():
            v = amount/S
            if fees is None:
                x,y = value(l,tuple(units),0,0,0,0)
                pre += v*x
                post += v*y
            else:
                for h,n in enumerate(units):
                    if not n:
                        continue
                    idle,paid = fees[h]
                    if not idle:
                        continue
                    reduced = units.copy()
                    reduced[h] -= 1
                    for fee,z in zip((idle,paid,paid,paid,paid/3),STATES):
                        x,y = value(l,tuple(reduced),*z)
                        pre += v*n*fee*x
                        post += v*n*fee*y
        scale = float(P.rows.weight(i,k)*P.rows.unit_cap(k)*perm(i+4,3)/2048**3)
        return pre*scale,post*scale
    return charge


STATES = ((0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))


def scan(i,mats,tables):
    for b in range(8,29,4):
        for k in range(3):
            charges = {}
            for j in range(b-4,b-1):
                if not P.shapes.active(j,k):
                    continue
                special = j+k==5
                if special not in charges:
                    charges[special] = closing(tables[b],b,k,special)
                vals = [charges[special](i,j,e,end) for e,end in enumerate(prefix(i,j,k,mats[j,k]))]
                pre,post = map(sum,zip(*vals))
                book = P.rows.read_interior(P.rows.WORD[i],j,k)/2**32
                print(i,j,16<<k,book,pre,post,*[x[1] for x in vals],flush=True)


def report(lines):
    from math import fsum, isclose, isfinite
    data = {}
    for line in lines:
        i,j,w,*raw = line.split()
        i,j,w = int(i),int(j),int(w)
        key = i,j,w
        assert key not in data
        book,pre,post,zero,*other = map(float,raw)
        assert len(other)==3-j%4 and isclose(zero+fsum(other),post)
        assert all(isfinite(x) and x>=0 for x in (book,pre,post,zero,*other))
        data[key] = book,pre,zero,fsum(other),post
    assert data.keys()=={(i,j,16<<k) for i in range(25) for j,k in CELLS}
    for title,extra in [('At least one extra-marker case',True),('No extra-marker case',False)]:
        print('##',title+'\n')
        print('| Row | Booked | Before | After, e=0 | After, e>0 | After, total |')
        print('|---:|---:|---:|---:|---:|---:|')
        for row in [*range(25),'Sum']:
            cells = [v for (i,j,w),v in data.items() if row in (i,'Sum')
                     and extra==any(P.shapes.needed(i+4,j,e) for e in range(1,4-j%4))]
            assert len(cells)==(47 if extra else 6)*(25 if row=='Sum' else 1)
            print('|',row,'|',' | '.join(f'{fsum(z):.8g}' for z in zip(*cells)),'|')
        print()


if __name__ == '__main__':
    if sys.argv[1:]==['--report']:
        report(sys.stdin)
        sys.exit(0)
    mats = build()
    for i in (map(int,sys.argv[1:]) if sys.argv[1:] else range(25)):
        scan(i,mats,suffix(i))
