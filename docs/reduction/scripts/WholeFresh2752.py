"""Extend the clipped inventory. Arguments like WholeTime, adding output via --fresh=PATH."""
from pathlib import Path
from collections import Counter
import runpy, sys, re
ctx=runpy.run_path(str(Path(__file__).with_name('WholeTime2752.py')))
live,cost,sign,fixed,index,R=[ctx[k] for k in 'live cost sign fixed index R'.split()]
ctx=ctx['ctx']
from hashlib import sha1,sha256
from statistics import median
builds=Path(sys.argv[3])
obj=ctx['obj'].copy()
obj.update({m:h for m,h in index('cae8a714ff').items() if m in fixed})
original_sizes=ctx['sizes'].copy()
for l in (Path(sys.argv[1])/'redirects.tsv').read_text().splitlines()[1:]:
    m,_,_,v=l.split('\t')
    if m in fixed:original_sizes[m]-=int(v)
hits={}
jobs=0
counts=Counter()
for p in sorted(builds.iterdir()):
    k=p.name.removeprefix('P-')
    if not re.match(r'\d{8}T\d{6}-',k) or k[:15]>='20261231T035900':continue
    if not (builds.parent/'done'/(p.name+'.json')).exists():continue
    jobs+=1
    for log in p.glob('*.log'):
        m=log.stem
        if m not in live or m in cost or m not in obj:continue
        counts['candidate']+=1
        src=log.with_suffix('.lean')
        if not src.exists() or not log.with_suffix('.olean').exists():continue
        data=src.read_bytes()
        if len(data)!=original_sizes[m] or sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()!=obj[m]:continue
        body=log.read_bytes()
        if b'error:' in body or b'error(' in body:continue
        elapsed=re.findall(rb'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',body)
        rss=re.findall(rb'(\d+)\s+maximum resident set size',body)
        if not elapsed or not rss:continue
        u,s=(sum(round(float(t[i])*100) for t in elapsed) for i in [1,2])
        hits[m]=min(hits.get(m,(10**12,)),(u+s,u,s,max(map(int,rss))))
print('hits',jobs,counts,len(hits),Counter('S' if m in fixed else 'sign' if m in sign else 'R' if m in R else 'bridge' for m in hits))
print('totals',sum(x[0] for x in hits.values()),sum(max(0,x[1]-300)+max(0,x[2]-640) for x in hits.values()),max([x[3] for x in hits.values()]+[0]))
print(sorted(hits.items(),key=lambda z:-z[1][0])[:6])
print(sha256(''.join(m+' '+' '.join(map(str,x))+'\n' for m,x in sorted(hits.items())).encode()).hexdigest())
out=''.join(m+' '+' '.join(map(str,x))+'\n' for m,x in sorted(hits.items())).encode()
assert sha256(out).hexdigest()=='2a1e4347006a3d23580e366352ce12c0d29814298e0de9de3e78b4776f581c65'
for a in sys.argv:
    if a.startswith('--fresh='):
        Path(a.split('=',1)[1]).write_bytes(out)
