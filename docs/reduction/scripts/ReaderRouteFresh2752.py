"""Fresh m/n process measurements over the exact 41-root graph.

Run from the same checkout and inputs as ReaderRouteTime2752.
Replicates are averaged per name and each name enters the sum once.
"""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from pathlib import Path
import csv
import hashlib
import re
import runpy
import sys

with redirect_stdout(StringIO()):
    base = runpy.run_path(str(Path(__file__).with_name('ReaderRouteTime2752.py')))
q = Path(sys.argv[1])
graph, groups = base['graph'], base['groups']
data = defaultdict(list)
states = defaultdict(list)
fail = []
unresolved = []
times = re.compile(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys')

for suffix, (probes, members) in zip('mn', groups):
    label = 'P-20261231T153250-primary-int3' + suffix
    job = q / 'builds' / label
    with (job / 'MANIFEST.tsv').open() as f:
        rows = {r['module']:r for r in csv.DictReader(f, delimiter='\t')}
    out = (job / 'build.out').read_text()
    codes = dict(re.findall(r'^(\w+) rc (-?\d+) ', out, re.M))
    for n in members:
        assert rows[n]['trace']==base['sources'][n][0]['trace']
        states[n].append(rows[n]['state'])
    print(suffix,Counter(rows[n]['state'] for n in members))
    scanned = set()
    for path in job.glob('*.log'):
        n = path.stem
        if n not in members:
            assert rows[n]['origin'] == 'x'
            continue
        row = rows[n]
        assert row['state']=='build'
        assert row['trace']==base['sources'][n][0]['trace']
        assert hashlib.sha256((job/(n+'.lean')).read_bytes()).hexdigest()==row['sha256']
        match = times.findall(path.read_text(errors='replace'))
        if len(match)!=1:
            unresolved.append((suffix,n,'timing'))
            continue
        real, user, system = map(float,match[0])
        if int(codes.get(n,'0')):
            fail.append((suffix,n,codes[n],real,user+system))
            continue
        trace = job / (n+'.trace')
        if not trace.exists() or trace.read_text().strip()!=row['trace'] or not (job/(n+'.olean')).is_file():
            unresolved.append((suffix,n,'artifact'))
            continue
        data[n].append((suffix,real,user+system))
        scanned.add(n)
    print(suffix,'roots',len(probes),'closure',len(members),'fresh successes',len(scanned),
          'roots with artifacts',sum((job/(n+'.olean')).is_file() for n in probes),
          'queue record moved to done',(q/'done'/(label+'.json')).exists())
print('failed attempts',len(fail),sorted(fail,key=lambda x:-x[3])[:30])
print('unresolved',len(unresolved),unresolved[:15])
print('successful union',len(data),'paired',sum(len(v)==2 for v in data.values()))
assert all(len(v) in (1,2) for v in data.values())

def avg(v,i):
    return sum(x[i] for x in v)/len(v)

def report(data):
    wall = {n:avg(v,1) for n,v in data.items()}
    cpu = sum(avg(v,2) for v in data.values())
    @lru_cache(None)
    def span(n):
        d,path=max([span(x) for x in graph[n] if x in graph] or [(0,[])])
        return d+wall.get(n,0),path+([n] if n in wall else [])
    total,path=max(span(n) for probes,_ in groups for n in probes)
    print('count',len(data),'real',round(sum(wall.values()),2),'cpu',round(cpu,2),
          'measured span',round(total,2),'measured nodes on path',len(path))
    print('heaviest on path',sorted(path,key=lambda k:-wall[k])[:8])
    print('time range',*(round(sum(f(x[1] for x in v) for v in data.values()),2)
                          for f in (min,max)))
    return wall

print('missing success by states',Counter(tuple(sorted(states[n])) for n in graph.keys()-data.keys()))
print('fresh successful roots',sum(n in data for probes,_ in groups for n in probes))
wall = report(data)
for i,n in enumerate(sorted(wall,key=lambda k:(-wall[k],k))[:20],1):
    v = data[n]
    seconds = [next((f'{a:.2f}' for tag,a,b in v if tag==s),'—') for s in 'mn']
    print(f'| {i} | {n} | {seconds[0]} | {seconds[1]} | {wall[n]:.2f} | {avg(v,2):.2f} |')
for n in ['Uniform2754PairedHighDirect','Uniform2754PairedHighBatch','Uniform2754PairedHighMediumGen','Uniform2754PairedHighGen']:
    print(n,data.get(n,[]))
combined = dict(data)
for n,(t,c) in base['measured'].items():
    if n not in base['failed']:
        combined.setdefault(n,[('i',t,c)])
mask, prior = base['mask'],base['prior']
assert (prior/(mask+'.trace')).read_text().strip()==base['old']['trace']
assert hashlib.sha256((prior/(mask+'.lean')).read_bytes()).hexdigest()==base['old']['sha256']
[(real,user,system)] = times.findall((prior/(mask+'.log')).read_text())
assert float(real)==base['mask_time']
combined.setdefault(mask,[('k',float(real),float(user)+float(system))])
print('augmenting only unmeasured names with i successes and k mask')
report(combined)
