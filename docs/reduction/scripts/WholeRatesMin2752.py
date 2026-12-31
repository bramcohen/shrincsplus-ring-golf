"""Measure five text passes on the queue sample. No Lean output files."""
from pathlib import Path
from hashlib import sha256
import runpy,sys

if not __debug__ or len(sys.argv)!=3:
    raise SystemExit('use python3 -I -B WholeRatesMin2752.py BUILDS MINIFIER')
root,script=map(Path,sys.argv[1:])
assert sha256(script.read_bytes()).hexdigest()=='2bf34e5ebaa19eed11206193847747573b8d4241601cea2081c4e07341f3cd75'
cal=runpy.run_path(str(Path(__file__).with_name('WholeRates2752.py')))
minify=runpy.run_path(str(script))['minify_text']
passes='comments docs trail blank indent'.split()
rows=[cal['one'](root,line) for line in cal['PLAN']]
print('group','module','source_B','min_B','cpu_per_min_kB','body_per_min_kB',sep='\t')
for r in rows:
    data=(root/r['job']/(r['module']+'.lean')).read_bytes()
    assert sha256(data).hexdigest()==r['sha256']
    steps=minify(data.decode(),passes)
    assert [p for p,t in steps]==passes
    n=len(steps[-1][1].encode())
    r['min_B']=n
    print(r['group'],r['module'],len(data),n,*(f'{r[k]*1000/n:.6f}' for k in ['cpu','body']),sep='\t')
print('group','source_B','min_B','cpu_per_min_kB','min/median/max','body_per_min_kB',sep='\t',file=sys.stderr)
for group in dict.fromkeys(r['group'] for r in rows):
    sample=[r for r in rows if r['group']==group]
    orig,n,c,b=[sum(r[k] for r in sample) for k in ['source_B','min_B','cpu','body']]
    spread=cal['spread']([1000*r['cpu']/r['min_B'] for r in sample])
    print(group,orig,n,f'{1000*c/n:.6f}',spread,f'{1000*b/n:.6f}',sep='\t',file=sys.stderr)
