"""Verify overlap exclusions for uninterrupted runs of two Trim.670 jobs."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import csv
import re
import sys

def lines(index,digest):
    raw = Path(sys.argv[index]).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode().splitlines()

schedule = lines(1,'fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce')
table = lines(2,'b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da')
products = lines(3,'cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8')
imports = lines(4,'db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf')
seeds = {m for m,*deps in map(str.split,imports) if 'Mathlib' in deps}
affected = set()
# Work in centiseconds and keep product shares rational.
cost = {}
for row in table:
    m,h,g,u,s,v,t,b,d = row.split()
    u,s,v,t = map(int,(u,s,v,t))
    if u<0:
        u,s = v,t
    cost[m] = max(0,u-300)+max(0,s-640) if u>=0 else 58

groups = [{} for _ in range(4)]
for row in csv.DictReader(products,delimiter='\t'):
    if row['retained']=='1':
        m = row['module']
        k = (0 if not re.search(r'Cell\d',m) else 1 if m.endswith('StepG')
             else 2 if 'Step' in m else 3)
        groups[k][m] = F(row['cpu'])
for g,b in zip(groups,[8930180,3199815,13347965,1974120]):
    total = sum(g.values())
    for m,value in g.items():
        assert m not in cost
        cost[m] = value*b/(10*total)

anc,peak,work = {},{},{}
seen = set()
for i,line in enumerate(schedule):
    name,_,_,rss,_,ds,ms = line.split('\t')
    assert name==f'B{i:03}'
    dep = {int(x[1:]) for x in ds.split()}
    anc[i] = dep.union(*(anc[j] for j in dep))
    if seeds.intersection(ms.split()) or dep & affected:
        affected.add(i)
    peak[i] = int(rss)
    assert not seen.intersection(ms.split())
    seen.update(ms.split())
    work[i] = 940+sum(cost.get(m,0) for m in ms.split())
assert anc.keys()-affected=={0,2,6}
assert len(work)==670 and cost.keys()<=seen and sum(work.values())==4272788

def check(x,j,solos,classes,credit):
    # Relax memory by x for both endpoints, even on unaffected jobs.
    def partners(i):
        return {k for k in anc if k!=i and i not in anc[k] and k not in anc[i]
                and peak[i]+peak[k]<=20*2**30+2*x}
    assert all(not partners(i) for i in solos)
    P = partners(j)
    assert P==set().union(*classes)
    cap = 0
    for group in classes:
        for a in group:
            for b in group:
                if a<b:
                    # Topological numbering fixes the only possible direction.
                    assert any(a in anc[k] for k in anc[b]-P)
        cap += max(work[k]-credit for k in group)
    assert not (P|solos|{j}) & {0,2,6}
    total = sum(work.values())+F('2421111.5204')-667*credit
    forced = sum(work[i]-credit for i in solos|{j})
    excess = total+forced-7200000
    print(j,x,sorted(P),float(excess/100),float(cap/100),float((excess-cap)/100))
    assert excess>cap
    return (excess-cap)*10000

solo = {176,228,230,231}
assert check(829374463,198,solo,[{206,192,186},{202}],0)==114845204
assert check(753221631,63,solo|{198},[{157,129,96,186,67,74,106,147,82},
                                      {153,93,123,70}],53)==1205204
