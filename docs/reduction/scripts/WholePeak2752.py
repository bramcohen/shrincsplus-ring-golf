"""Rescreen all matched peak observations in a frozen queue window."""
from pathlib import Path
import runpy, sys, re
ctx=runpy.run_path(str(Path(__file__).with_name('WholeTime2752.py')))
live,fixed,index=[ctx[k] for k in 'live fixed index'.split()]
ctx=ctx['ctx']
from hashlib import sha1,sha256
from statistics import median
builds=Path(sys.argv[3])
obj=ctx['obj'].copy()
obj.update({m:h for m,h in index('cae8a714ff').items() if m in fixed})
hits={}
jobs=0
for p in sorted(builds.iterdir()):
    k=p.name.removeprefix('P-')
    if not re.match(r'\d{8}T\d{6}-',k) or k[:15]>='20261231T035900':continue
    if not (builds.parent/'done'/(p.name+'.json')).exists():continue
    jobs+=1
    for log in p.glob('*.log'):
        m=log.stem
        if m not in ctx["g"] or m not in obj:continue
        src=log.with_suffix('.lean')
        if not src.exists() or not log.with_suffix('.olean').exists():continue
        data=src.read_bytes()
        if sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()!=obj[m]:continue
        body=log.read_bytes()
        if b'error:' in body or b'error(' in body:continue
        elapsed=re.findall(rb'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',body)
        rss=re.findall(rb'(\d+)\s+maximum resident set size',body)
        if not elapsed or not rss:continue
        hits.setdefault(m,[]).append(max(map(int,rss)))
G=2**30
old=ctx['rss']
delta={m:max(v)-max(old[m],7*G) for m,v in hits.items() if max(v)>max(old[m],7*G)}
print('total',jobs,len(hits),sum(map(len,hits.values())),len(hits.keys()&live),sum(max(v)>7*G for v in hits.values()))
spreads=sorted(max(v)-min(v) for v in hits.values() if len(v)>1)
print('range',len(spreads),median(spreads),spreads[9*len(spreads)//10],max(spreads))
print('delta',len(delta),sum(delta.values())/G)
print('top',sorted(delta.items(),key=lambda v:-v[1])[:12])
print('outside',sorted(((max(v),m) for m,v in hits.items() if m not in live),reverse=True)[:6])
data=''.join(m+' '+' '.join(map(str,sorted(v)))+'\n' for m,v in sorted(hits.items())).encode()
print('sha',sha256(data).hexdigest())
Path(sys.argv[-1]).write_bytes(data)
