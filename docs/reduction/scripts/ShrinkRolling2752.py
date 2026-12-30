"""Pack rolling certificates. Supply private source, output and module suffixes."""
import ast
import hashlib
from pathlib import Path
import re
import sys


def pack(xs):
    z=0
    for x in reversed(xs):
        t=(x&-x).bit_length()-1 if x else 0
        m=x>>t
        assert t<256 and 0<=m<2**98
        b=53 if m<2**53 else 98
        z=(z<<(9+b))+(m<<9)+(256 if b==98 else 0)+t
    tail=z
    for v in xs:
        b=98 if tail&256 else 53
        assert ((tail>>9)%(1<<b))<<(tail%256)==v
        tail>>=9+b
    assert tail==0
    return f'({len(xs)},{z:#x})'


src,out=map(Path,sys.argv[1:3])
out.mkdir(exist_ok=True,parents=True)
for n in sys.argv[3:]:
    old='Uniform2754HighSourceRolling'+n
    new=old.replace('Rolling','Encoded')
    raw=(src/(old+'.lean')).read_bytes()
    names=[]
    def replace(m):
        a=ast.literal_eval(m[2])
        assert len(a)==79
        names.append((m[1],sum(map(len,a))))
        rows=',\n  '.join(map(pack,a))
        return f'def {m[1]} : Ledger := eval% ShrinkRolling2752.ledger [\n  {rows}]'
    text='import ShrinkRolling2752\n'+re.sub(r'def (\w+) : Ledger := (\[.*?\]\])',replace,raw.decode(),flags=re.S)
    assert len(names)==(1 if n=='Archive' else 2)
    (out/(new+'.lean')).write_text(text)
    print(n,hashlib.sha256(raw).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),len(raw),len(text.encode()),sum(a for _,a in names))
    ns=re.search('namespace (\\S+)',text)[1]
    audit='import '+old+'\n'+text.split('theorem ')[0].replace('namespace '+ns,'namespace '+ns+'.Trial'+n)
    for x,_ in names:
        audit+=f'theorem same_{x} : {x} = _root_.{ns}.{x} := rfl\n#print axioms same_{x}\n'
    audit+=f'end\nend {ns}.Trial{n}\n'
    (out/('ShrinkRollingAudit'+n+'2752.lean')).write_text(audit)
