"""Combine local Rank runs with explicit goals for the group checks."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import re
import runpy
import sys

script=Path(__file__).with_name('ProductSegments2752.py')
args=sys.argv
try:
    sys.argv=[str(script)]
    with redirect_stdout(StringIO()):
        pieces=runpy.run_path(str(script))
finally:
    sys.argv=args
out=pieces['out']
original=assembly=count=0
for f in sorted(pieces['base'].glob(pieces['prefix']+'?_?.lean')):
    text=f.read_text()
    original+=len(text.encode())
    s=out.get(f.name,text)
    tag=f.stem[-3:]
    a=s.index('theorem grpK_')
    b=s.index('theorem accK_')
    z=s.index('#print axioms accK_')
    ns=re.findall(r'^theorem (grpK_\w+)',s[a:b],re.M)
    n=len(ns)
    assert n>=5 and s[a:b].count('decide +kernel')==n
    assert ns==re.findall(r'^#print axioms (grpK_\w+)',s[a:b],re.M)
    assert ns==[f'grpK_{tag}_{k}_{r}' for k,r in re.findall(r'\((\d+), (\d+)\)',s[b:z])]
    tup='  exact ⟨'+', '.join(ns)+'⟩'
    assert s.count(tup)==1
    proof='  refine ⟨'+', '.join(['?_']*n)+'⟩\n  all_goals decide +kernel'
    t=s[:a]+s[b:].replace(tup,proof)
    t=t.replace('one declaration `grpK_'+tag+'_k_r` per group','one goal per group')
    assert 'grpK_' not in t
    assert s[z:]==t[t.index('#print axioms accK_'):]
    count+=n
    assembly+=len(t.encode())
    out[f.name]=t
    print(tag,n,len(text.encode()),len(t.encode()))
assert len(out)==81 and count==253
digest=sha256()
for name,s in sorted(out.items()):
    digest.update(name.encode()+b'\0'+s.encode()+b'\0')
assert digest.hexdigest()=='6d2bf3218c5c7a32ea3f02cca30621ce8a91639f784724658b54a5dd83a51551'
if len(args)==2:
    dest=Path(args[1])
    dest.mkdir()
    for name,s in out.items():
        (dest/name).write_text(s)
print('goals',count,'old',original,'new',assembly)
print('sha256',digest.hexdigest())
