"""Read-only source and certificate counts for ReaderCostAudit2752."""
import csv
from decimal import Decimal
from itertools import product
from math import comb
from pathlib import Path
import re
import sys


def states():
    for s in product(range(10), repeat=5):
        if s[0] <= 8 and sum(s) <= 9:
            yield s


def supported(j, s):
    k, x, y, h, w = s
    if j == 0:
        return k >= 1 and x + y + h + w == 0
    if j == 1:
        return h + w == 0
    if j == 2:
        return w == 0
    return j in (3, 11) or w == 0 or sum(s) == 9


def keys(j):
    for tx, ty, tz in product(range(2), repeat=3):
        for z in range(tz, 11 if j >= 3 else 1):
            for y in range(ty, 11-z if j >= 2 else 1):
                for x in range(tx, 11-z-y):
                    for k in range(11-z-y-x):
                        yield k, x, y, z, tx, ty, tz


def poly_args(j, q, key):
    k, x, y, z, _, ty, tz = key
    p, den = {1: (16, 61440), 2: (16, 61440), 3: (31, 122880),
              4: (481, 1966080)}.get(j, (1, 4096))
    return q-k-x-y-z, y, z, ty, tz, p, den


def check(args):
    n, y, z, ty, tz, p, den = args
    lo, hi = den//2048, den//1024
    ys = [lo]*(y-ty) + [hi]*ty
    zs = [lo]*(z-tz) + [hi]*tz + [p]*n
    # Multiply independently in the total-degree-six quotient.
    row = {(0, 0): 1}
    for i, b in enumerate(ys+zs):
        for (a, c), v in list(row.items()):
            if a+c < 6:
                row[a, c+1] = row.get((a, c+1), 0) + v*b
                if i >= len(ys):
                    row[a+1, c] = row.get((a+1, c), 0) + v*b
    radix = 1 << 256
    def digits(bs):
        v = 1
        for b in bs:
            v = v * (1+b*radix) % (radix**7)
        return [(v >> (256*i)) % radix for i in range(7)]
    u, v = digits(ys), digits(zs)
    for a in range(7):
        for c in range(7-a):
            assert row.get((a,c), 0) == sum(u[i]*v[a+c-i]*comb(a+c-i,a)
                                            for i in range(c+1))


def count_tables(mods, path):
    old = new = pairs = sums = ranks = 0
    profile = [0, 0, 0]
    reduced = depot = 0
    for name, r in mods.items():
        if r['kind'] != 'excluded':
            continue
        if 'RimArithmeticFusionDepot' in name:
            data = (path / (name+'.lean')).read_bytes()
            assert len(data) == int(r['bytes'])
            depot += (data.index(b'def domain')-data.index(b'def col0')
                      - len(b'def store : Shelf := shelf n w table\n'))
            continue
        prof = 'PairedLowProfile' in name
        if not prof and not ('RimArithmeticFusion' in name and 'Trim' in name):
            continue
        data = (path / (name+'.lean')).read_bytes()
        assert len(data) == int(r['bytes'])
        if prof:
            for i, label in enumerate((b'low', b'high', b'wide')):
                b = data.split(b'def '+label+b' : Table :=', 1)[1].split(b'\ndef ',1)[0]
                profile[i] += len(b)
                if i != 1:
                    flag = 'true' if i == 2 else 'false'
                    t = 'registered 16 '+name[-1]+' k d '+flag+' i'
                    reduced += len(b)-len((' fun k d i => (capital '+t+', slab '+t+')').encode())
            continue
        old += len(data)
        expr = iter(re.findall(rb'decide \((Adaptive\.prune [^\n]+\n[^\n]+?) = bothAt c h\)', data))
        def render(m):
            nonlocal pairs, sums, ranks
            if m[1] in (b'a0', b'a1'):
                ranks += 1
                return b'def '+m[1]+b' : List RankAtom := compact p'+m[1][1:]+b'\n'
            if m[1] == b'both':
                pairs += 1
                rhs = next(expr, None)
                assert rhs, name
            else:
                sums += 1
                rhs = re.search(rb'def check \(c [^\n]*?decide \(([^\n]+?) = answer c h\)', data)[1]
            return b'def '+m[1]+b'At (c h : \xe2\x84\x95) : \xe2\x84\xa4 := '+rhs+b'\n'
        pat = rb'^def (a[01]|both|finalTable) : List (?:RankAtom := readBank [^\n]*\n|[^\n]*:= \[[^\]]*\]\ndef \1At [^\n]*\n[^\n]*\n)'
        out = re.sub(pat, render, data, flags=re.M)
        assert next(expr, None) is None
        assert not re.search(rb'^def (both|finalTable) :|:= readBank ',out,re.M)
        new += len(out)
    print('trim bytes old new saved, pair sum rank counts',old,new,old-new,pairs,sums,ranks)
    print('profile RHS low high wide, saved low+wide, depot saved',*profile,reduced,depot)


def main():
    with open(sys.argv[1], encoding='utf-8') as f:
        mods = {r['module']: r for r in csv.DictReader(f, delimiter='\t')}
    def seconds(names):
        return sum(Decimal(mods[m]['best_s'] or '0') for m in names)
    step = {m:int(g[1]) for m in mods if (g:=re.fullmatch(
        r'Uniform2752FinalPProductCell(\d+)_(?:16|32)StepG',m))}
    assert min(step.values()) >= 9
    for m, q in step.items():
        text = (Path(__file__).resolve().parents[1]/'src'/(m+'.lean')).read_text()
        assert f'checkRange 0 2002 (checkGuardAt {q} ' in text
        assert set(map(int,re.findall(r'checkWellFormedAt \d+ stateBankCell (\d+)', text))) == set(range(12))
    ss = list(states())
    groups = {(k,x+y,h,w) for k,x,y,h,w in ss}
    counts = [sum(supported(j,s) for s in ss) for j in range(12)]
    print('StepG modules timed seconds, q count',len(step),sum(bool(mods[m]['best_s']) for m in step),seconds(step),len(set(step.values())))
    print('supported by date',*counts)
    print('wf rows, original 72, reflexive 48',*(sum(counts)*len(step)*i for i in (1,72,48)))
    print('guard rows -> quotient, lanes -> quotient',len(ss),len(groups),len(ss)*49*len(step),len(groups)*49*len(set(step.values())))
    loads = [f'Uniform2754Load{q}A' for q in range(16,22)]
    print('Load seconds, keys per stage',seconds(loads),*[len(list(keys(j))) for j in range(1,11)])
    count = unique = 0
    shapes = set()
    for q in range(16,22):
        args = [poly_args(j,q,key) for j in range(1,11) for key in keys(j)]
        count += len(args)
        unique += len(set(args))
        shapes.update(args)
    assert (1+2*1920)**21 < 2**256
    for arg in shapes:
        check(arg)
    print('poly calls, within-module keys, verified shapes',count,unique,len(shapes))
    count_tables(mods,Path(sys.argv[2]))
    print('closure bytes',sum(int(r['bytes']) for r in mods.values()))


if __name__ == '__main__':
    main()
