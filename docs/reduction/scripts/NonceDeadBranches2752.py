"""Screen namespace-only references, excluding unverified generated code."""
import re,subprocess
from pathlib import Path
import sys
def git(*args):
    return subprocess.check_output(['git',*args])
sizes={m:int(v) for m,v,l in (r.split('\t') for r in Path(sys.argv[1]).read_text().splitlines()[1:])}
pat='Debt|FifthWindow|Return2049|Observe'
files=[]
for rev in ('cae8a714ff','315d20a4c','6263f64d0','445934e31'):
    hits=git('grep','-wnE',pat,rev,'--','src/*.lean').decode().splitlines()
    other=[]
    names=set()
    for row in hits:
        _,file,i,t=row.split(':',3)
        if t.strip().startswith('--'):continue
        names.add(file)
        if not re.fullmatch(r'(namespace|end) ([\w.]*\.)?(Debt|FifthWindow|Return2049|Observe)',t):other.append(row)
    print(rev,len(names),len(other),other[:1])
    if not files:files=sorted(names)
    assert sorted(names)==files and not other
total=0
for f in files:
    m=f[4:-5]
    data=git('show','cae8a714ff:'+f)
    assert all(data==git('show',r+':'+f) for r in ('315d20a4c','6263f64d0','445934e31'))
    assert data.count(b'\ninstance ')=={'Counts':2,'Ledger':1}.get(m,0)
    assert not re.search(rb'(?m)^(?:attribute|notation|export|initialize|syntax|@\[|elab|macro|infix)',data)
    body=b''.join(l for l in data.splitlines(True) if not l.startswith(
        (b'import ',b'end',b'section',b'noncomputable section',b'namespace ',b'set_option ',b'variable ',b'open ',b'#',b'--',b'/')))
    v=len(re.sub(rb'\s+',b'',re.sub(rb'[A-Za-z_][A-Za-z_0-9]{3,}',b'xx',body)))
    print(m,len(data),sizes[m],len(body),v)
    total+=v
print(total,sum(sizes[f[4:-5]] for f in files))
