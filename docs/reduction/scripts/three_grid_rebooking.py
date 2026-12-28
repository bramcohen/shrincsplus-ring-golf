"""Aligned first-use prices to compare with early restart row excesses."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache, partial
from math import ceil, comb, factorial, perm
from pathlib import Path
import importlib.util
import sys


def load(name):
    file = Path(__file__).with_name(name+'.py')
    spec = importlib.util.spec_from_file_location(name,file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


V = load('three_grid_slots')
O = load('three_grid_outer')
F = load('Uniform2754WorkerThreeFirstUse')
U, S = V.U, V.S


def tables(i,cut):
    H = i+5
    X,L = U.R.X,U.R.U.L
    half = partial(X.supply,slotter=partial(L.chosen,u=Q(1,2)))
    suffix = dict(X.tables(H,cut+4,half))[cut+4]
    rows = half(H,cut)
    result = []
    for count in range(4):
        def build(n,b):
            return {k:{z:v for z,v in row.items() if z[2]-z[3]>=count}
                    for k,row in rows.items()}
        result.append(X.roll(H,cut,suffix,build))
    return result


def opening(i,cut,mats,index=0):
    w = 16<<index
    n = i+4
    st = Counter({(0,l,n-l,0,0,0,0,0):ceil(Q(comb(n,l)*(w-1)**(n-l)*S,w**n))
                  for l in range(1,n+1)})
    for d in range(0,cut,4):
        st = V.evolve(d,st,*mats,cut=cut,boundary=cut-8,labels=n)
    return st


def names(cut):
    if cut==28:
        # At 28 retain the single-site and near accounts of Outer.
        return Counter({(l,m-l,0):comb(m,l)*v for m,v in
                        sum((U.roles(s,True,True) for s in range(3)),Counter()).items()
                        for l in range(m+1)})
    if cut <= 20:
        return F.named()
    assert cut == 24
    # At the terminal site 36 test every site, including lag two.
    result = Counter()
    for profile,count in Counter(F.profile(y) for y in range(4096)).items():
        for far,middle,near in F.SHAPES:
            idle = F.ROLES[near][0]//2
            poly = Counter({(0,0,0):Q(count*idle,4096)})
            for r in (far,middle,near):
                for z,v in list(poly.items()):
                    for lane,p in enumerate(profile):
                        key = list(z)
                        key[lane] += 1
                        poly[tuple(key)] += v*max(p[r],2 if r==4 else 1)*F.PEAK
            result.update(poly)
    return result


def charge(i,cut,groups,ts,idle=Q(1),index=0):
    named = names(cut)
    old = F.PEAK + max(sum(U.prim(v) for v in range(7,cut))+Q(index,1920),
                       sum(Q(1<<max(0,11-d),2048) for d in range(9,cut-1)))/512
    young = Q(6,2048*512)
    rates = [(1,1,Q(1,4),Q(1,4)),(0,1,1,Q(1,4)),(old/idle,)*4,
             (Q(1,512)+young,)+(F.PEAK+young,)*3]

    @cache
    def close(k,h,g,u,x,a=0,b=0,c=0,d=0):
        if not h+g+u+x:
            total = 0
            for (l,y,z),v in named.items():
                ways = factorial(a)*factorial(b+l)*factorial(c+y)*factorial(d+z)
                total += v*ways*ts[l].get((k,a,b+l,c+y,d+z),0)
            return ceil(total*S)
        counts = [h,g,u,x]
        r = next(j for j,count in enumerate(counts) if count)
        counts[r] -= 1
        total = close(k,*counts,a,b,c,d) if r>=2 else 0
        for w,lanes in zip(rates[r],((a+1,b,c,d),(a,b+1,c,d),(a,b,c+1,d),(a,b,c,d+1))):
            if w:
                total += w*close(k,*counts,*lanes)
        return ceil(total)

    def settle(held,k,h,g,u,x):
        value = close(k+1,h,g,u,x)
        if held is not None:
            later = max(0,cut-8-held)
            for r in range(4):
                fee = F.PEAK if held+3+11<=cut+4*r else Q(1,512)
                lanes = [int(t==r) for t in range(4)]
                value += ceil((fee+Q(later,512**2))*close(k+1,h,g,u,x,*lanes))
            value = ceil(value/idle)
        return value
    pay = sum(v*settle(held,*key) for held,end in groups for key,v in end.items())
    close.cache_clear()
    return U.P.rows.weight(i,index)*U.P.rows.unit_cap(index)*perm(i+4,3)*Q(pay,2048**3*S*S)


def split(i,cut,full,direct,idle=Q(1),index=0):
    w = 16<<index
    n = i+4
    refund = [(idle.denominator**j,idle.numerator**j) for j in range(n+1)]
    step = partial(O.step,cut=cut,labels=n,refund=refund)
    hit = tuple({d:O.selected(ms[d],ns[d]) for d in ms if d}
                for ms,ns in zip(full,direct))
    zero = Counter({(0,l,n-l,0,0,0,0,0):ceil(Q(comb(n,l)*(w-1)**(n-l)*S,w**n)*idle**(n-3-l))
                    for l in range(1,n+1)})
    one,many = Counter(),Counter()
    before = {}
    for d in range(0,cut,4):
        before[d] = zero
        if d:
            many = step(d,many,full)[0]
            many.update(step(d,one,hit)[0])
            one = step(d,one,direct)[0]
            one.update(step(d,zero,hit)[0])
        zero = step(d,zero,direct)[0]
    yield None,zero+many
    for mark in range(4,cut,4):
        done,tagged = step(mark,before[mark],hit,choose=True)
        if mark==cut-8:
            # Three named candidates with a factor four each.
            named = Counter({key:12*v for key,v in before[mark].items()})
            done.update(step(mark,named,hit,named=True)[0])
        for d in range(mark+4,cut,4):
            done = step(d,done,direct)[0]
            released,tagged = step(d,tagged,direct,held=mark)
            done.update(released)
        yield None,done
        yield mark,tagged


def published():
    """Read the two existing conditional comparisons, in whole ticks."""
    import re
    def rows(file):
        doc = Path(__file__).resolve().parents[1]/('Uniform2754WorkerThree'+file+'.md')
        result = {}
        for line in doc.read_text().splitlines():
            if re.match(r'^\| \d+ \|',line):
                i,*rest = map(int,line.replace(',','').strip('|').split('|'))
                assert i not in result and len(rest)==4
                result[i] = rest
        assert set(result)==set(range(11))
        return result
    early = rows('Restarts')
    first = rows('FirstUse')
    out = {}
    for i in early:
        booked,used,_,_ = early[i]
        total,safe,sharp,slack = first[i]
        assert total-safe==slack and sharp<=safe
        assert total==booking(i,12)
        assert booked==sum(U.P.rows.read_interior(U.P.rows.WORD[i],j,k)
                           for j in range(4,7) for k in range(3) if j+k>=5)
        out[i] = booked-used,slack,total-sharp
    return out


def booking(i,cut):
    return U.P.rows.read_interior(U.P.rows.WORD[i],cut-1,0)


def replay(cut,indices):
    assert cut in (20,24) and all(0<=i<=10 for i in indices)
    mats = V.build(False,cut)
    direct = V.build(True,cut) if 10 in indices else None
    for i in indices:
        ts = tables(i,cut)
        if i==10:
            q = O.idle.idle_cap(cut)
            assert (Q(42,128)+Q(14**2,128*256))/q**2<Q(1,2)
            groups = split(i,cut,mats,direct,q)
            cost = ceil(F.TICKS*charge(i,cut,groups,ts,q))
        else:
            cost = ceil(F.TICKS*charge(i,cut,[(None,opening(i,cut,mats))],ts))
        book = booking(i,cut)
        print('price',i,cut-1,book,cost,book-cost,flush=True)


def allocate(lines):
    """Keep the row total fixed. Issue no new bookings for a short row."""
    cells = {i:{} for i in range(11)}
    late = {}
    for line in lines:
        cols = line.split()
        if not cols:
            continue
        if cols[0]=='price':
            i,j,b,p,diff = map(int,cols[1:])
            assert j in (19,23) and b==booking(i,j+1) and b-p==diff
            assert (i,j) not in late and p>0
            late[i,j] = b,p
        elif cols[0].isdigit() and len(cols)>=7:
            i,j,w,b,p,*parts = map(int,cols)
            assert j in (4,5,6) and 0<=sum(parts)-p<len(parts)==8-j
            assert b==U.P.rows.read_interior(U.P.rows.WORD[i],j,{16:0,32:1,64:2}[w])
            assert (j,w) not in cells[i] and p>0
            cells[i][j,w] = b,p
    print('row date width original upper proposed')
    for i,(diff,safe,_) in published().items():
        row = cells[i]
        assert len(row)==8 and sum(b-p for b,p in row.values())==diff
        book = booking(i,12)
        row[11,16] = book,book-safe
        for j in (19,23):
            if (i,j) in late:
                b,p = late[i,j]
                if b>=p:
                    row[j,16] = b,p
        balance = sum(b-p for b,p in row.values())
        if balance<0:
            print('short',i,-balance)
            continue
        allocated = 0
        for (j,w),(b,p) in sorted(row.items()):
            new = p + (balance if j==11 else 0)
            assert new>=p
            allocated += new
            print(i,j,w,b,p,new)
        assert allocated==sum(b for b,p in row.values())
        print('covered',i,balance)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions for the ledger checks.')
    if sys.argv[1:]==['--allocate']:
        allocate(sys.stdin)
    elif len(sys.argv)==1:
        for i,(early,safe,sharp) in published().items():
            print(i,early,safe,sharp,early+safe,early+sharp)
    else:
        F.check_sites()
        F.check_caps()
        cut = int(sys.argv[1])
        replay(cut,list(map(int,sys.argv[2:])) or ([10,9,8,7] if cut==20 else [10,9]))
