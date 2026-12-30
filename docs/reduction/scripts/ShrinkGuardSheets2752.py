"""Fuse reduced guard certificates. Pass private source, output and two-digit cuts."""
from pathlib import Path
import hashlib
import re
import sys

src,out=map(Path,sys.argv[1:3])
out.mkdir(exist_ok=True,parents=True)
prefix='Uniform2754RimArithmeticEndReduced'

def sha(t):
    return hashlib.sha256(t.encode()).hexdigest()

for k in sys.argv[3:]:
    a=(src/(prefix+'Data'+k+'.lean')).read_text()
    p=(src/(prefix+'Pages'+k+'.lean')).read_text()
    data=[int(v,16) for v in re.findall('0x[0-9a-f]+',a)]
    values=[int(v,16) for v in re.findall('0x[0-9a-f]+',p)]
    s=[0]*70
    for x in data:
        v=x%32768
        r=(x>>29)+(((x>>16)%8192)<<464)
        for j in range((x>>15)%2,70,2):
            s[j]+=v
            v*=r
    assert s==values
    ns=a.splitlines()[1][10:]
    th=[line for line in a.splitlines() if line.startswith('theorem sorted')]
    assert len(th)==(1 if k[0]==k[1] else 2)
    head=f'''import Mathlib.Tactic.Eval
import {prefix}Book
namespace {ns}
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
'''
    defs=f'''def data{k} : Data := eval% sorted ({k[0]},{k[1]})
def pages{k} : Pages := eval% (List.range 35).map (page data{k})
'''
    tail=p[p.index('private theorem part'):p.index('#print axioms')]
    names=[x.split()[1] for x in th]+re.findall('private theorem (\\w+)',tail)+['cert'+k]
    assert len(names)==len(th)+6
    text=head+defs+'\n'.join(th)+'\n'+tail+''.join('#print axioms '+x+'\n' for x in names)+'end '+ns+'\n'
    (out/(prefix+'Sheet'+k+'.lean')).write_text(text)
    print(k,sha(a),sha(p),sha(text),len((a+p).encode()),len(text.encode()),len(data),len(names))
    if k in ('00','01'):
        audit=f'import {prefix}Pages{k}\n'+head+f'namespace Trial{k}\n'+defs+th[0]+f'''
theorem sameData : data{k} = _root_.{ns}.data{k} :=
  sorted{k}.symm.trans _root_.{ns}.sorted{k}
theorem samePages : pages{k} = _root_.{ns}.pages{k} := rfl
#print axioms sorted{k}
#print axioms sameData
#print axioms samePages
end Trial{k}
end {ns}
'''
        (out/('ShrinkGuardAudit'+k+'2752.lean')).write_text(audit)
