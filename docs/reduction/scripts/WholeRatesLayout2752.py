"""Distinguish the per-module ledger from FS layout estimates for the same samples."""
from pathlib import Path
from hashlib import sha256
import csv,re,runpy,sys

assert __debug__
root,ledger=map(Path,sys.argv[1:])
assert sha256(ledger.read_bytes()).hexdigest()=='58ecbfc97fa9346e151b6eecd47fb97c04f60606f3b00b5c9b37a741b2d75c71'
with ledger.open() as f:
    mods={r['module'] for r in csv.DictReader(f,delimiter='\t')}
cal=runpy.run_path(str(Path(__file__).with_name('WholeRates2752.py')))
rows=[cal['one'](root,line) for line in cal['PLAN']]
assert len(mods)==10195 and not mods.intersection(r['module'] for r in rows)
def layout(s):
    for _ in range(8):
        if '/-' not in s:break
        s=re.sub(r'/-((?!/-|-/)[\s\S])*?-/',' ',s)
    lines=re.sub(r'--[^\n]*','',s).splitlines()
    return sum(len(v.strip().encode())+1 for v in lines if v.strip())

print('group','module','source_B','FS_B','cpu_per_FS_kB','body_per_FS_kB',sep='\t')
for r in rows:
    b=(root/r['job']/(r['module']+'.lean')).read_bytes()
    assert sha256(b).hexdigest()==r['sha256']
    n=layout(b.decode())
    r['FS_B']=n
    print(r['group'],r['module'],len(b),n,*(f'{r[k]*1000/n:.6f}' for k in ['cpu','body']),sep='\t')
print('group','source_B','FS_B','cpu_per_FS_kB','min/median/max','body_per_FS_kB',sep='\t',file=sys.stderr)
for group in dict.fromkeys(r['group'] for r in rows):
    sample=[r for r in rows if r['group']==group]
    orig,n,c,b=[sum(r[k] for r in sample) for k in ['source_B','FS_B','cpu','body']]
    spread=cal['spread']([1000*r['cpu']/r['FS_B'] for r in sample])
    print(group,orig,n,f'{1000*c/n:.6f}',spread,f'{1000*b/n:.6f}',sep='\t',file=sys.stderr)
