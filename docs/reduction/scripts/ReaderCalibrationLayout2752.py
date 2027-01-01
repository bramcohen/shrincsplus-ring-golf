"""Pair exact-source layout sizes and timed reader measurements."""
from decimal import Decimal as D
from pathlib import Path
from statistics import median
from collections import defaultdict
import csv
def read(p):
    with p.open() as f:
        return list(csv.DictReader(f,delimiter='\t'))
sizes={r['file']:r for r in read(Path(__file__).with_suffix('.tsv'))}
groups=defaultdict(list)
for r in read(Path(__file__).with_name('ReaderCalibration2752.tsv')):
    z=sizes.pop('Uniform2752Reader'+r['suffix']+'.lean')
    assert z['orig']==r['bytes']
    b,m=D(z['orig']),D(z['indent'])
    h=D(r['thm'])
    cpu=D(r['user'])+D(r['sys'])
    groups[r['group']].append((b,m,h,cpu))
assert not sizes
groups['All']=sum(groups.values(),[])
for g,a in groups.items():
    b,m,h,cpu=map(sum,zip(*a))
    rates=[1000*v/y for x,y,t,v in a]
    print(f'| {g} | {b} | {m} | {m/b:.4f} | {m/h:.1f} | {cpu*1000/m:.3f} | {min(rates):.3f} / {median(rates):.3f} / {max(rates):.3f} |')
