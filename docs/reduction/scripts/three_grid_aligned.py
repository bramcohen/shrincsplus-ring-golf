"""Conditional aligned comparison for the first eleven rows."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil,comb
from pathlib import Path
from unittest.mock import patch
import importlib.util
import sys
import tempfile

spec = importlib.util.spec_from_file_location('rebook',Path(__file__).with_name('three_grid_rebooking.py'))
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)
W = M.load('Uniform2754WorkerThreeRestarts')
R = W.load('three_grid_restarts')
V,U,F = M.V,M.U,M.F


def early(cut):
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'words')
        R.P.M.compile_words(exe)
        with R.P.M.processor(exe) as worker:
            if cut==4:
                return R.matrix(worker,0,3,2,0)
            start = R.matrix(worker,0,6,1,0)
            return start,[R.matrix(worker,4,7,k,0) for k in range(3)]


@cache
def fourth():
    out = Counter()
    for profile,count in Counter(F.profile(y) for y in range(4096)).items():
        poly = Counter({(0,0,0):Q(2*count,4096)})
        for r in F.SHAPES[2]:
            for z,v in list(poly.items()):
                for lane,p in enumerate(profile):
                    key = list(z)
                    key[lane] += 1
                    poly[tuple(key)] += v*p[r]*F.PEAK
        out.update(poly)
    return out


def short(i,cut,index,mats,ts):
    if cut==4:
        assert index==2
        n = i+1
        end = Counter()
        for c in range(1,n+1):
            owner = Q(comb(n,c)*63**(n-c),64**n)
            for l,mass in mats[c,0]:
                end[l+1,n-c,0,c-l] += ceil(owner*mass)
        rates = ((1,Q(1,63*16),R.first(2,8),F.PEAK,F.PEAK),
                 (1,)*5,(1,0,Q(1,512),Q(1,512),F.PEAK))
        named = fourth()
    else:
        start,cols = mats
        end = R.prefix(i,index,start,cols[index])
        rates = Unit.ordinary(R,index)
        named = F.named()
    total = Q(0)
    for l,table in enumerate(ts):
        names = {key:v for key,v in named.items() if key[0]==l}
        with patch.object(W,'named',return_value=names),patch.object(W,'ordinary',return_value=rates):
            total += W.settle(R,i,cut-1,index,[end],table,0)[0]
    return total


def variants(cut,mats):
    yield mats
    ordinary,slots = mats
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp)/'pairs')
        import subprocess
        subprocess.run(['c++','-O3','-std=c++17','-isystem','/opt/homebrew/include',
                        '-L/opt/homebrew/lib',str(Path(U.__file__).with_suffix('.cpp')),
                        '-lgmpxx','-lgmp','-o',exe],check=True)
        with U.P.M.processor(exe) as worker:
            for index in (1,2):
                w = 16<<index
                def site(v):
                    if v<7-index:
                        return Q(0)
                    return max(Q(U.H.cap(w<<v)-(1<<v)//2049,(w-1)<<v),F.PEAK)
                for v in range(7,cut):
                    assert site(v)<=U.prim(v)
                with patch.object(U,'prim',site):
                    word = U.mat(worker,4,False,True,True,cut==12,cut=cut)
                yield ordinary|{4:word},slots


def widen(cut,k,mats,direct):
    # A double-unit release can occur at 8-k. In the two newly
    # reachable slots a selected outer may need twice the site price.
    if not k or cut<16:
        return mats
    adjusted = []
    for source,plain in zip(mats,direct):
        result = source.copy()
        for d in (12,16):
            if d>=cut:
                continue
            count = sum(d-1<=v<=d+3 for v in range(17-k,17))
            if count:
                extra = M.O.selected(source[d],plain[d])
                for key,entries in extra.items():
                    full = {row[:-1]:row[-1] for row in source[d][key]}
                    extra[key] = [(*row[:-1],full[row[:-1]]+((1<<count)-1)*row[-1])
                                  for row in entries]
                result[d] = extra
        adjusted.append(result)
    return tuple(adjusted)


def output(i,cut,k,cost):
    booked = U.P.rows.read_interior(U.P.rows.WORD[i],cut-1,k)
    p = ceil(cost*F.TICKS)
    print('cell',i,cut-1,16<<k,booked,p,booked-p,flush=True)


def one(i,cut,k,mats,ts,direct=None):
    if cut<=8:
        return short(i,cut,k,mats,ts)
    if i==10 and k==0 and cut>=16:
        q = M.O.idle.idle_cap(cut)
        return M.charge(i,cut,M.split(i,cut,mats,direct,q,k),ts,q,k)
    return M.charge(i,cut,[(None,M.opening(i,cut,mats,k))],ts,index=k)


def replay(cut,rows):
    assert cut in range(4,29,4) and all(i in range(11) for i in rows)
    Unit.check_factors()
    Unit.check_gaps()
    F.check_caps()
    F.check_sites()
    if cut<=8:
        mats = early(cut)
        direct = None
    else:
        full = V.build(False,cut)
        direct = V.build(True,cut) if cut>=16 else None
        mats = [widen(cut,k,ms,direct) for k,ms in enumerate(variants(cut,full))]
    for i in rows:
        ts = dict(unit_tables(i,cut))[cut]
        if cut==28:
            assert not any(z[4] and v for table in ts for z,v in table.items())
        if cut<=8:
            ts = list(map(W.scaled,ts))
        for k in ([2] if cut==4 else range(3)):
            output(i,cut,k,one(i,cut,k,mats if cut<=8 else mats[k],ts,direct))


def report(lines):
    cells = {}
    for line in lines:
        if not line.startswith('cell '):
            continue
        i,j,w,b,p,diff = map(int,line.split()[1:])
        key = i,j,w
        assert key not in cells and b-p==diff and p>0
        assert b==U.P.rows.read_interior(U.P.rows.WORD[i],j,{16:0,32:1,64:2}[w])
        cells[key] = b,p
    expected = {(i,j,16<<k) for i in range(11) for j in range(3,28,4)
                for k in range(3) if j+k>=5}
    assert cells.keys()==expected
    print('| Row | Booked | Charge | Date 7 balance | Other aligned balance | Net | Over |')
    print('|---:|---:|---:|---:|---:|---:|---:|')
    for i in range(11):
        row = [(j,b,p) for (r,j,w),(b,p) in cells.items() if i==r]
        book = sum(b for j,b,p in row)
        cost = sum(p for j,b,p in row)
        seven = sum(b-p for j,b,p in row if j==7)
        count = sum(p>b for j,b,p in row)
        print(f'| {i} | {book} | {cost} | {seven} | {book-cost-seven} | {book-cost} | {count} |')


    return cells


def transfer(i,cells):
    rows = U.P.rows
    word = rows.WORD[i]
    costs = {(j,{16:0,32:1,64:2}[w]):p for (r,j,w),(b,p) in cells.items() if i==r}
    assert len(costs)==27
    spare = {z:rows.read_interior(word,*z)-v for z,v in costs.items()}
    assert sum(spare.values())>=0
    delta = {z:-v for z,v in spare.items() if v<0}
    debt = sum(delta.values())
    for z,v in sorted(spare.items(),key=lambda item:(-item[1],item[0])):
        if not debt:
            break
        if v>0:
            delta[z] = -min(v,debt)
            debt += delta[z]
    assert not debt and not sum(delta.values())
    packed = word+sum(v << (48*(3*(j-1)+k)) for (j,k),v in delta.items())
    total = 0
    for j in range(44):
        for k in range(3):
            old = rows.read_interior(word,j,k)
            new = rows.read_interior(packed,j,k)
            assert new==old+delta.get((j,k),0) and new>=costs.get((j,k),0)
            total += new
            if new!=old:
                print('move',i,j,16<<k,old,costs[j,k],new)
    assert total==rows.TICKS[i]
    print('checked',i,len(delta),sum(spare.values()))


def combined(lines):
    early = {}
    aligned = []
    for line in lines:
        cols = line.split()
        if not cols:
            continue
        if cols[0]=='cell':
            aligned.append(line)
        elif cols[0].isdigit() and len(cols)>=7:
            i,j,w,b,p,*parts = map(int,cols)
            k = {16:0,32:1,64:2}[w]
            assert 0<=i<=10 and (j,k) in R.CELLS and (i,j,w) not in early
            assert b==U.P.rows.read_interior(U.P.rows.WORD[i],j,k)
            assert 0<=sum(parts)-p<len(parts)==8-j and p>0
            early[i,j,w] = b,p
    assert len(early)==88
    cells = report(aligned)
    cells.update(early)
    for i in range(11):
        row = [(b,p) for (r,j,w),(b,p) in cells.items() if r==i]
        b,p = map(sum,zip(*row))
        print('total',i,b,p,b-p)
        if b>=p:
            transfer(i,cells)
        else:
            print('short',i,p-b)


Unit = M.load('Uniform2754WorkerThreeUnitReturn')


def unit_tables(i,earliest=4):
    from functools import partial
    H = i+5
    X,L = U.R.X,U.R.U.L
    half = partial(X.supply,slotter=partial(L.chosen,u=Q(1,2)))
    _,initial = next(X.tables(H,32,half))
    tail = {key:ceil(Unit.S*v) for key,v in initial.items() if v}
    for b in range(28,earliest-1,-4):
        supply = half(H,b)
        tables = []
        for l in range(4):
            sub = {k:{z:v for z,v in row.items() if z[2]-z[3]>=l}
                   for k,row in supply.items()}
            current = Unit.roll(H,tail,sub)
            if H==5:
                assert current==Unit.reference(H,tail,sub)
            if not l:
                next_tail = current
            tables.append({key:Q(v,Unit.S) for key,v in current.items()})
        yield b,tables
        tail = next_tail


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    if sys.argv[1:]==['--moves']:
        combined(sys.stdin)
    elif sys.argv[1:]==['--report']:
        report(sys.stdin)
    else:
        replay(int(sys.argv[1]),list(map(int,sys.argv[2:])) or range(10,-1,-1))
