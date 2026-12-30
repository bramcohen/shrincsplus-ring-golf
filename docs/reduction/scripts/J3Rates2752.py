"""Audit the packed rate design against the frozen Fold, with no Lean generation.

python3 -B docs/reduction/scripts/J3Rates2752.py
Use --all for all bands or --pair K Q for just one pair.
"""
import argparse
import ast
from collections import Counter
from functools import cache, lru_cache
from math import factorial
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorFold as F

BITS = 208
B = 1 << BITS
MENU = ((),(4,),(2,6),(1,3,7),(1,2,4,8),(1,2,3,6,12))


@cache
def constants(q,c):
    fees, cols = F.tariff(q,c)
    factors = [0]*6
    total = 0
    for (key,i,d),m in fees:
        a,b = key.count(6),key.count(7)
        assert a+b == len(key) and a+b+d <= 4 and 0 <= i < 6
        n = m * factorial(a) * factorial(b) * factorial(d) * factorial(4-a-b-d)
        factors[i] += n << (BITS*(60-11*a-15*b-d))
        total += n
    assert total*(1+3*65535)**4 < B
    for count,w,terms in cols:
        assert count <= 64 and w < 160
        mask = (1<<w)-1
        assert all(n < 1<<(w*count) for k,n in terms)
        for i in range(count):
            assert sum((n>>(w*i)&mask)*65535**len(k) for k,n in terms) < 1<<w
    return tuple(factors),total


def fee24(C,v):
    base = 1 + (v[6] << (BITS*11)) + (v[7] << (BITS*15))
    acc = sum(n*(base+(x<<BITS))**4 for n,x in zip(C,v[:6],strict=True))
    return (acc >> (BITS*60)) & (B-1)


def reference(q,c,v):
    return sum(m*F.prod(v[i] for i in key)*v[w]**d
               for (key,w,d),m in F.tariff(q,c)[0])


def transport():
    for name in ['JN','JG','LN']:
        path = 'Uniform2752InteriorBandTransportCheck'+('G' if name=='JG' else '')+'.lean'
        src = (Path(__file__).resolve().parents[3]/'src'/path).read_text()
        rows = ast.literal_eval(next(line for line in src.splitlines()
                                     if line.startswith('def '+name+' ')).split(':= ')[1])
        if name=='LN':
            assert len(rows)==6
            rows = [r for group in rows for r in group]
        assert all(min(r)>=0 for r in rows)
        print(name,'max sum',max(map(sum,rows)))
        assert max(map(sum,rows)) <= (360 if name=='LN' else 4040)
    assert max(max(F.X.basic(u,q)) for u in (16,32,64) for q in range(4,29)) < 128
    assert max(max(F.X.allowances(t)) for t in (False,True)) <= 36
    assert (4040+360*6+15)*(2**31-1)+256*2**25+2**20 < 2**47


def audit():
    codes = {d+11*a+15*b for a in range(5) for b in range(5-a)
             for d in range(5-a-b)}
    assert len(codes)==35 and max(codes)==60
    pairs = {(q,c) for q in range(4,29) for c in F.X.F.coverage(q)[:36]}
    layouts = set()
    bound = 0
    for q,c in sorted(pairs):
        C,total = constants(q,c)
        bound = max(bound,total*(1+3*65535)**4)
        layouts.add((C,F.tariff(q,c)[1]))
        for v in [(0,)*8,(32,)*8,(65535,)*8,tuple(32+91*i for i in range(8))]:
            assert fee24(C,v)==24*reference(q,c,v)
    print('columns hex',sum(4+((n-1)*160+(coef>>((n-1)*w)).bit_length()+3)//4
                            for _,cols in layouts for n,w,p in cols for key,coef in p))
    print('load/coverage',len(pairs),'layouts',len(layouts),'bound bits',bound.bit_length(),
          'fee hex',sum(4+(n.bit_length()+3)//4 for C,_ in layouts for n in C),flush=True)


def schedule():
    plan = (Path(__file__).resolve().parents[3]/'src/Uniform2752InteriorBandPlan.lean').read_text()
    inputs = re.findall(r"\| (\d), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)",plan)
    assert len(inputs)==75
    for k,q,a,b in sorted((int(k),int(q),int(a,16),int(b,16)) for k,q,a,b in inputs):
        for t,code in enumerate([a,b]):
            for j in range(5-k if t else 1,28):
                caps = [x for x in MENU[code//6**j%6] if x<q]+[q]
                for e in caps:
                    yield k,q,e,j,bool(t)


stats = Counter()


@lru_cache(maxsize=32768)
def price(q,c,y):
    v = y[2:]
    assert len(v)==8 and 32 <= min(y) <= max(y) <= 65535
    C,_ = constants(q,c)
    h = (fee24(C,v)+287)//288 + ((y[0]+y[1])<<128)
    donors,charge = F.price(q,c,y)
    assert h == (reference(q,c,v)+11)//12 + ((y[0]+y[1])<<128)
    assert (h+(1<<56)-1)>>56 == charge
    stats['max_donor'] = max(stats['max_donor'],max(donors))
    assert max(donors) < 1<<31
    return donors,charge


def check(seq):
    for k,q,e,j,t in seq:
        rates = F.P.rates(16<<k,q,e,j,t,cover_price=price)
        stats['bands'] += 1
        slots = [slot for row in rates.slots for slot in row]
        stats['fee_bits'] = max(stats['fee_bits'],max(s.fee for s in slots).bit_length())
        assert stats['fee_bits'] <= 95
        assert max(s.maximum for s in slots) <= 65536
        assert max(map(max,rates.arrivals)) < 65536
        assert max(map(max,rates.front)) < 65536 and max(rates.guard)<65536
        if stats['bands']%250==0:
            print(dict(stats),price.cache_info(),flush=True)
    print(dict(stats),price.cache_info(),flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--all',action='store_true')
    cli.add_argument('--pair',type=int,nargs=2,metavar=('K','Q'))
    args = cli.parse_args()
    transport()
    audit()
    bands = list(schedule())
    assert len(bands)==9704
    print('ordinary',sum(8*(35-j) for _,_,_,j,_ in bands))
    model = lambda j: 919-348*(j-1)/14 if j<=15 else 571-319*(j-15)/12
    print('shared hours',sum(model(j) for _,_,_,j,_ in bands)/3600000)
    if args.pair:
        check([x for x in bands if x[:2]==tuple(args.pair)])
    elif args.all:
        check(bands)
    else:
        check(bands[::109])
