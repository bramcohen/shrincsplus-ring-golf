"""Restricted direct proof-charge estimate including nonzero restarts."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import importlib.util
import sys
import tempfile

spec = importlib.util.spec_from_file_location('screen', Path(__file__).with_name('three_grid_screen.py'))
D = importlib.util.module_from_spec(spec)
spec.loader.exec_module(D)
B, R, P = D.B, D.R, D.P


def fees(i,j,k,e):
    if not e or not B.needed(i+4,j,e):
        return 1,0
    idle = active = Q(0)
    # For an active cell s=2 is always eligible. The extra condition
    # depends on date, width, length and generation only.
    for atom in B.SHAPES:
        if atom[0]!=e or not B.eligible_s(i+4,j,2,k,atom):
            continue
        a,_ = atom[1]
        n = (16<<k) << (j+1+e+a)
        p = B.fraction_s(i+4,j,atom)*Q(n//2049,n)
        idle += p
        active += p*Q(3<<a,1024)
    return idle,active


def cell(worker,N,i,j,k):
    values = []
    shared = {}
    for e in range(4-j%4):
        idle,active = fees(i,j,k,e)
        def roles(s,lag):
            out = Counter()
            for g,x in D.proposed(s,lag).items():
                out[g] += x*idle
                if active:
                    out[g+1] += x*active
            return out
        base = R.prefix(j,k,i,limit=N,restart=e,shared=shared)
        values.append(float(sum(R.price(worker,N,j,base,s,roles) for s in range(3)
                                if B.eligible_s(i+4,j,s,k,(0,None)))))
    book = P.rows.read_interior(P.rows.WORD[i],j,k)/2**32
    print(i,j,16<<k,book,*values,flush=True)


def run(N,rows,dates=range(4,25)):
    if N not in range(1,12) or any(i not in range(25) for i in rows):
        raise SystemExit('Expected degree 1 through 11 and rows 0 through 24')
    with tempfile.TemporaryDirectory() as tmp:
        exe, fw = str(Path(tmp)/'words'), str(Path(tmp)/'forward')
        P.M.compile_words(exe)
        R.compile_forward(fw)
        R.check(fw)
        with P.M.processor(exe) as R.H.worker, P.M.processor(fw) as worker:
            R.init(worker,N)
            for i in rows:
                for j in dates:
                    for k in range(3):
                        if j%4!=3 and B.active(j,k):
                            cell(worker,N,i,j,k)


def report(lines, sensitivity=False):
    from math import fsum, isclose, isfinite
    import re
    screen = Path(__file__).resolve().parents[1]/'ThreeGridScreen.md'
    reference = {}
    for part in screen.read_text().split('\n## Row ')[1:]:
        if not part.splitlines()[0].isdigit():
            continue
        i = int(part.splitlines()[0])
        for line in part.splitlines():
            if re.match(r'^\| [0-9]+ \| (16|32|64) \| E',line):
                _,j,w,_,_,_,x,_,_ = line.split('|')
                reference[i,int(j),int(w)] = float(x)
    assert len(reference)==1175
    wanted = [8,9,10,11,12,16] if sensitivity else list(range(25))
    data = {}
    for line in lines:
        i,j,w,*raw = line.split()
        key = i,j,w = int(i),int(j),int(w)
        assert key not in data
        book,zero,*rest = map(float,raw)
        assert len(rest)==3-j%4 and all(isfinite(x) and x>=0 for x in (book,zero,*rest))
        assert book==P.rows.read_interior(P.rows.WORD[i],j,{16:0,32:1,64:2}[w])/2**32
        if not sensitivity:
            assert isclose(reference[key],zero,rel_tol=6e-9)
        data[key] = book,zero,fsum(rest)
    assert data.keys()=={k for k in reference if k[0] in wanted}
    print('| Row | Booked | e=0 | e>0 | Total | % booked | Cells over |')
    print('|---:|---:|---:|---:|---:|---:|---:|')
    for row in wanted + ([] if sensitivity else ['Sum']):
        cells = [v for (i,j,w),v in data.items() if row in (i,'Sum')]
        assert len(cells)==(1175 if row=='Sum' else 47)
        b,x,y = map(fsum,zip(*cells))
        count = sum(c+d>a for a,c,d in cells)
        print(f'| {row} | {b:.8g} | {x:.8g} | {y:.8g} | {x+y:.8g} | {100*(x+y)/b:.2f} | {count} |')


def all_rows(lines,subset=False):
    """One row per original load, adding every restart length once."""
    from math import fsum,isclose,isfinite
    import re
    text = (Path(__file__).resolve().parents[1]/'ThreeGridScreen.md').read_text()
    cells = {}
    for part in text.split('\n## Row ')[1:]:
        if not part.splitlines()[0].isdigit():
            continue
        i = int(part.splitlines()[0])
        for line in part.splitlines():
            if re.match(r'^\| [0-9]+ \| (16|32|64) \|',line):
                _,j,w,_,_,_,x,_,_ = line.split('|')
                j,w = int(j),int(w)
                book = P.rows.read_interior(P.rows.WORD[i],j,{16:0,32:1,64:2}[w])/2**32
                cells[i,j,w] = book,float(x),0 if j%4==3 else None
    assert len(cells)==1800
    for line in lines:
        i,j,w,*raw = line.split()
        key = int(i),int(j),int(w)
        b,x,rest = cells[key]
        book,zero,*other = map(float,raw)
        assert rest is None and b==book and isclose(x,zero,rel_tol=6e-9)
        assert len(other)==3-key[1]%4 and all(isfinite(v) and v>=0 for v in other)
        cells[key] = b,zero,fsum(other)
    if subset:
        doc = Path(__file__).resolve().parents[1]/'ThreeGridAligned.md'
        totals = doc.read_text().split('## Combined allocation')[1].split('## Reproduction')[0]
        print('| Row | Booked | Restricted | Conditional upper | Difference |')
        print('|---:|---:|---:|---:|---:|')
        seen = set()
        for line in totals.splitlines():
            if re.match(r'^\| [0-9]+ \|',line):
                i,_,_,_,booked,upper,_ = map(int,line.strip('|').split('|'))
                assert i not in seen
                seen.add(i)
                group = [v for (r,j,w),v in cells.items() if i==r and (4<=j<=6 or j%4==3)]
                assert len(group)==27 and fsum(v[0] for v in group)==booked/2**32
                restricted = fsum(x+z for b,x,z in group)
                cap = upper/2**32
                print(f'| {i} | {booked/2**32:.8g} | {restricted:.8g} | {cap:.8g} | {cap-restricted:.8g} |')
        assert seen==set(range(11))
        return
    assert all(z is not None for b,x,z in cells.values())
    print('| Row | Booked | e=0 | Positive e | Total | % booked | Cells over |')
    print('|---:|---:|---:|---:|---:|---:|---:|')
    for row in [*range(25),'Sum']:
        group = [v for (i,j,w),v in cells.items() if row in (i,'Sum')]
        assert len(group)==(1800 if row=='Sum' else 72)
        b,x,y = map(fsum,zip(*group))
        if row!='Sum':
            assert b==P.rows.TICKS[row]/2**32
        count = sum(c+d>a for a,c,d in group)
        print(f'| {row} | {b:.8g} | {x:.8g} | {y:.8g} | {x+y:.8g} | {100*(x+y)/b:.2f} | {count} |')


if __name__ == '__main__':
    if sys.argv[1:] in (['--report'],['--sensitivity']):
        report(sys.stdin,sys.argv[1]=='--sensitivity')
    elif sys.argv[1:] in (['--all-rows'],['--compare']):
        all_rows(sys.stdin,sys.argv[1]=='--compare')
    elif sys.argv[1:2]==['--tail']:
        run(7,list(map(int,sys.argv[2:])) or range(25),range(25,27))
    elif len(sys.argv)==1:
        raise SystemExit('Use DEGREE [ROWS ...], --report or --sensitivity')

    else:
        run(int(sys.argv[1]),list(map(int,sys.argv[2:])) or range(25))
