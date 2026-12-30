"""Check the packed J3 arithmetic against Fold. Run with python3 -B."""
from collections import Counter, defaultdict
from functools import cache
from math import prod
from pathlib import Path
import re

import Uniform2754WorkerThreeInteriorFold as F

W = 896
M = (1 << W) - 1
S = 16 * W
SUPPORT = ((0,), (8, 12, 14), (15,), (15,))


def sizes():
    for b, ss in enumerate(SUPPORT):
        kind = Counter()
        for s in ss:
            for d in [-1] + [i for i in range(4) if s >> i & 1]:
                tab = F.masks(b, s, d)
                kind['tables'] += 1
                for (c, h, j), (v, total) in tab.items():
                    n = len(str(v)) + len(str(total)) + 6
                    kind['full'] += n
                    if d == -1 and j:
                        continue
                    kind['cells'] += 1
                    kind['projected'] += n
                    if d == -1 and s != ss[0]:
                        assert (v, total) == F.masks(b, ss[0], d)[c, h, j]
                        continue
                    kind['hex'] += 4 + (v.bit_length() + 3) // 4
                    assert sum((v >> (431*i)) & F.R.MASK for i in range(16)) == total
        print(b, dict(kind))


@cache
def law(b, s, d, c, j):
    tab = F.masks(b, s, d)
    row = bound = 0
    for h in range(F.W.sizes(b)[2] + 1):
        v, w = tab.get((c, h, j), (0, 0))
        row += sum(((v >> (431*i)) & F.R.MASK) << (S*h + W*i) for i in range(16))
        bound = max(bound, w)
    return row, bound


def cut(v, width, top, limit):
    return v & (-1 << (width * max(0, top - limit)))


def split(v, fees, rel, free, last):
    quiet = (1 << rel) if 0 <= rel < 4 else 0
    clean = ((v >> (W*quiet)) & M) << 352
    for i in reversed(range(4)):
        t = W << i
        a, b = v & ((1 << t)-1), v >> t
        if i == rel:
            v = b << 88
        else:
            v = (a << 88) + b * (F.COST if free == 1 << i else fees[i])
    return (v, 0) if last else (clean, v - clean)


@cache
def tail_base(b, s, d):
    k, l = F.limits(b)
    _, before, after = F.W.sizes(b)
    z = sum(2 << i for i in range(4) if s >> i & 1)
    x = 16*s.bit_count() - z
    v = F.step([1], 16-(2 << d), 2 << d) if d >= 0 else [1]
    out = []
    for c in range(min(before+1, 29)):
        u = v
        row = []
        for m in range(15-int(d >= 0) if s else 1):
            if c >= k or m >= 5:
                den = 16**(c+m+(d>=0)+max(c-k,0)) * (2*F.B*F.U)**m * F.factorial(m)
                scale, rem = divmod(F.MASS, den)
                assert not rem
                row.append((m, sum(n << (h*W) for h,n in enumerate(u[:after+1])) * scale))
            u = F.step(u, x, z)
        out.append(row)
        v = F.step(v, 15, 1)
    return out


@cache
def tail_band(b, s, d, hi, lo):
    k,l = F.limits(b)
    acc = [defaultdict(int) for _ in range(k+int(b!=0))]
    shift = W*(F.W.sizes(b)[2]+1)
    for c,row in enumerate(tail_base(b,s,d)):
        for m,v in row:
            t = cut(v, W, c+m+(d>=0), hi)
            old = cut(v, W, c+m+(d>=0), min(lo,hi)) if lo else 0
            acc[min(c,k)][m] += t+(old<<shift)
    return [sorted(g.items()) for g in acc]


def packed(book, sites, hi, lo, slots, rel, last, force=-1, free=0):
    s = sum(1<<i for i,n in enumerate(sites) if n)
    assert s in SUPPORT[book] and max(sites) < 65536
    assert all(slot.fee < (1 << 112) for slot in slots)
    assert not free or free.bit_length()-1 > rel
    k,l = F.limits(book)
    after = F.W.sizes(book)[2]
    out = [defaultdict(lambda: [0]*6) for _ in range(k+(book!=0))]
    for c in range(k):
        all_h = old_h = limit = 0
        for m, weights in enumerate(F.R.weights(sites,c,force)[:5 if s else 1]):
            v = 0
            for d,j,w in weights:
                raw, bound = law(book,s,d,c,j)
                v += w*raw
                limit += w*bound
            top = c+m+(force>=0)
            all_h += cut(v,S,top,hi)
            if lo:
                old_h += cut(v,S,top,min(hi,lo))
        assert limit <= F.R.MASK
        for tag, v in enumerate((old_h, all_h-old_h)):
            while v:
                h = ((v & -v).bit_length()-1)//S
                x = (v >> (h*S)) & ((1<<S)-1)
                v -= x << (h*S)
                fees = [slot.excluding(c if i<rel else h) for i,slot in enumerate(slots)]
                a,z = split(x,fees,rel,free,last)
                if a or z:
                    sc = 16**max(0,h-l) * (F.MASS//F.R.MASS)
                    out[c][min(h,l)][3*tag] += a*sc
                    out[c][min(h,l)][3*tag+1] += z*sc
    cap = prod(max(F.COST,slot.fee) for slot in slots)
    for c,row in enumerate(tail_band(book,s,force,hi,lo)):
        p = max(0,max(sites)-F.U*min(c,k))
        both = 0
        for m,a in reversed(row):
            both = both*p+a
        old,total = divmod(both, 1<<(W*(after+1)))
        if not row:
            continue
        scale = cap*p**row[0][0]
        for tag,v in enumerate((old,total-old)):
            for h in range(after+1):
                x = (v >> (W*h)) & M
                if scale*x:
                    out[min(c,k)][min(h,l)][3*tag+2] += scale*x*16**max(0,h-l)
    return tuple(tuple((h,*a) for h,a in sorted(row.items())) for row in out)


def certify():
    """Flat polynomial checks. The proof also needs the original pack failure checks."""
    total = Counter()
    for b, ss in enumerate(SUPPORT):
        n, _, after = F.W.sizes(b)
        k = F.limits(b)[0]
        for s in ss:
            count = 5 if s else 1
            for d in [-1]+[i for i in range(4) if s>>i&1]:
                stride = (n*(16*n)**(k+count-2+(d>=0))*4**(count-1)).bit_length()
                width = 1 << (stride*(after+1))
                def word(v):
                    return v[0]+(v[1]<<stride)
                groups = [[(word(v[0]),sum(word(v[i+1]) for i in range(4) if s>>i&1),
                            mult*(word(v[d+1]) if d>=0 else 1)) for v,mult in g.items()]
                          for g in F.W.CH.profiles(b)]
                for c in range(k):
                    for m in range(count):
                        total['slices'] += 1
                        raw = []
                        for group in groups:
                            subtotal = 0
                            for e,a,p in group:
                                x = p*e**c*a**m
                                subtotal += x%width if c+m else x
                            raw.append(subtotal)
                            total['terms'] += len(group)
                            total['raw_hex'] += 4+(subtotal.bit_length()+3)//4
                        direct = raw[:]
                        for bit in (1,2,4,8):
                            for i in range(16):
                                if not i & bit:
                                    direct[i] -= direct[i|bit]
                                    assert direct[i] >= 0
                        assert direct == F.W.pack(raw)
                        den = n*(16*n)**(c+m+(d>=0))*(2*F.B)**m*F.factorial(m)
                        for h in range(min(c+m+(d>=0),after)+1):
                            fs = [(v>>(stride*h)) % (1<<stride) for v in direct]
                            assert sum(fs) == (raw[0]>>(stride*h)) % (1<<stride)
                            z = [(t*(1<<320)+den-1)//den for t in fs]
                            v = sum(x<<(431*i) for i,x in enumerate(z))
                            assert (v,sum(z)) == F.masks(b,s,d)[c,h,m]
                            total['pairs'] += 1
                            total['hex_v'] += 4+(v.bit_length()+3)//4
                            total['hex_w'] += 4+(sum(z).bit_length()+3)//4
    print('full table validation',total)


def carry():
    for b, ss in enumerate(SUPPORT):
        for s in ss:
            sites = tuple(65535 if s>>i&1 else 0 for i in range(4))
            worst = max(sum(w*law(b,s,d,c,j)[1]
                            for row in F.R.weights(sites,c,f)[:5 if s else 1] for d,j,w in row)
                        for f in [-1]+[i for i in range(4) if s>>i&1]
                        for c in range(F.limits(b)[0]))
            print('carry bits',b,s,worst.bit_length())
            assert worst <= F.R.MASK


def census():
    plan = (Path(__file__).resolve().parents[3]/'src/Uniform2752InteriorBandPlan.lean').read_text()
    menu = [[],[4],[2,6],[1,3,7],[1,2,4,8],[1,2,3,6,12]]
    cnt = Counter()
    for k,q,a,b in re.findall(r"\| (\d), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",plan):
        u,q = 16<<int(k),int(q)
        base = F.X.basic(u,q)
        for t,code in enumerate((a,b)):
            for j in range(5-int(k) if t else 1,28):
                m = int(code,16)//6**j%6
                caps = [v for v in menu[m] if v<q]+[q]
                for e,prev in zip(caps,[0]+caps):
                    cnt['bands'] += 1
                    cnt['ordinary'] += 8*(35-j)
                    cnt['representatives'] += sum(1<<min(3,x//4) for x in range(j+1,36))
                    for block in range(11):
                        book = 0 if not block else 1 if block==1 else 2 if block<8 else 3
                        ss = base[4*block:4*block+4]
                        s = sum(1<<i for i,x in enumerate(ss) if x)
                        assert s in SUPPORT[book]
                        flags = 4 if block==10 else 2**min(block,3)
                        local = [i for i in range(4) if j<4*block+i<=j+(2 if t else 6)]
                        force = [i for i in local if ss[i]]
                        cnt['ops'] += flags*(1+len(local)+len(force))
                        cnt['plain'] += flags
                        n = F.limits(book)[0]
                        for forced,count in enumerate([1+len(local),len(force)]):
                            if not count:
                                continue
                            rows = sum(min(c+forced+(5 if s else 1),F.W.sizes(book)[2]+1)
                                       for c in range(n))
                            cnt['splits'] += flags*count*rows*(1+bool(prev and block<9))
                            cores = flags//2 if block!=10 else 4
                            cores = max(1,cores)*(len(force) if forced else 1)
                            cnt['cores'] += cores
                            cnt['laws'] += cores*n*((5 if forced else 1+4*s.bit_count()))
                            if s:
                                cnt['folded'] += cores*(n*(10-forced)+15-forced)
                            cnt['tail'] += cores*sum(len(row) for row in tail_base(book,s,force[0] if forced else -1))
    print(cnt)
    print('per band', {k:round(v/cnt['bands'],2) for k,v in cnt.items()})


def check():
    calls = 0
    for b,ss in enumerate(SUPPORT):
        for s in ss:
            for rel in range(-1,5):
                sites = tuple(141+i*53 if s>>i&1 else 0 for i in range(4))
                slots = tuple(F.P.Slot(F.COST*(i+1)//3, 111+117*i) for i in range(4))
                for hi,lo in [(33,0),(4,2),(33,33)]:
                    for d,free in [(-1,0)]+[(-1,1<<i) for i in range(4) if i>rel]+[
                            (i,0) for i in range(4) if i>rel and sites[i]]:
                        args = b,sites,hi,lo,slots,rel,b==3,d,free
                        expected = tuple(tuple(sorted(r)) for r in F.matrix(*args))
                        assert packed(*args) == expected, args
                        calls += 1
    print('matching matrices',calls)


def replay(pair):
    plan = (Path(__file__).resolve().parents[3]/'src/Uniform2752InteriorBandPlan.lean').read_text()
    menu = [[],[4],[2,6],[1,3,7],[1,2,4,8],[1,2,3,6,12]]
    codes = {(int(k),int(q)):(int(a,16),int(b,16)) for k,q,a,b in re.findall(
        r"\| (\d), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",plan)}
    ref = F.matrix
    cases = [(0,21,False,1),(1,4,True,4),(2,28,False,27),(0,12,True,11)]
    if pair:
        k,q = pair
        cases = [(k,q,t,j) for t in (False,True) for j in range(5-k if t else 1,28)]
    ops = bands = 0
    for k,q,t,j in cases:
        u = 16<<k
        m = codes[k,q][t]//6**j%6
        caps = [v for v in menu[m] if v<q]+[q]
        for e,prev in zip(caps,[0]+caps):
            prices = F.P.rates(u,q,e,j,t,cover_price=F.price)
            args = u,q,j,t,e,prev,prices
            ans = F.value(*args)
            count = 0
            def compare(*a,**kw):
                nonlocal count
                r = packed(*a,**kw)
                assert r == tuple(tuple(sorted(row)) for row in ref(*a,**kw))
                count += 1
                return r
            try:
                F.matrix = compare
                assert F.value(*args) == ans
            finally:
                F.matrix = ref
            ops += count
            bands += 1
            if bands == 1:
                print('first band',args[:-1],count,ans,flush=True)
    print('matching bands',bands,'matching operator calls',ops)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--sample', action='store_true')
    parser.add_argument('--pair', nargs=2, type=int, metavar=('K', 'Q'))
    options = parser.parse_args()
    sizes()
    certify()
    carry()
    census()
    check()
    if options.sample or options.pair:
        replay(options.pair)
