"""Partition modelled body CPU without assigning unknown work to ordinary pilots."""
from pathlib import Path
from hashlib import sha256
import runpy,sys
from math import fsum

z=runpy.run_path(str(Path(__file__).with_name('WholeSerial2752.py')))
w=z['w']
graph=z['g']
rows=[]
for threshold,cap,limit,n in [(3,256,13,189),(3,72,10,283),(2,72,10,499)]:
    path=Path(sys.argv[-2]+f'.{n}.tsv')
    assert not path.exists(), 'use a fresh output stem'
    z['run'](threshold,cap,limit)
    groups={k:[] for k in ('B003','B032','B009','heavy','product','replace','unplaced')}
    for line in path.read_text().splitlines():
        _,solo,_,_,_,names=line.split('\t')
        members=names.split()
        ordinary=min([(17,'B003'),(40,'B032'),(72,'B009')],key=lambda pair:abs(pair[0]-len(members)))[1]
        for m in members:
            if m in z['censored']:label='replace'
            elif m not in w['live'] and m not in w['pc']:label='unplaced'
            elif solo=='1':label='heavy'
            elif m in w['pc']:label='product'
            else:label=ordinary
            groups[label].append(m)
    assert set(graph)==set().union(*map(set,groups.values()))
    assert sum(map(len,groups.values()))==len(graph)
    assert len(groups['replace'])==2
    for model,target in zip(reversed(w['models']),[60640.995204,68895.733065]):
        assert abs(fsum(model.values())/1000+24211.115204-target)<1e-6
    for k,ms in groups.items():
        costs=[fsum(model[m] for m in ms)/1000 for model in reversed(w['models'])]
        if k=='unplaced':
            assert costs==[0,0]
            costs=[24211.115204]*2
        rows.append(f'{n} {k} {len(ms)} {costs[0]:.6f} {costs[1]:.6f}\n')
out=''.join(rows)
print(out,sha256(out.encode()).hexdigest())
