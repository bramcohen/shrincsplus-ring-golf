"""Stage high prices and keep all checks through the public scheduled109 theorem."""
import sys
import re
from pathlib import Path
from hashlib import sha256
from collections import Counter
from graphlib import TopologicalSorter

root,out=map(Path,sys.argv[1:3])
out.mkdir()
p='Uniform2754PairedHigh'
suf='Packed2752'
caps='Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps'
ns='Alias29.PairLite.Tape.P2Kernel.Tile.Compact'
tags={q:[f'Q{q}B{b}' for b in range(10,1,-1)]+
      [f'Q{q}B1U{u}' for u in ((16,32) if q==30 else (16,32,64))] for q in (30,34,44)}
modules=set()
for q,ts in tags.items():
    modules.add(p+f'Q{q}Entry')
    for t in ts:
        modules.update(p+t+k for k in ['Data','Wide']+[f'K{i}' for i in range(6)])
for pattern in ['Bundle*','Q*Joined']:
    modules.update(x.stem for x in Path('src').glob(p+pattern+'.lean'))
modules.update(p+k for k in ('Bind','Duo','DuoSound','DuoSchedule'))
assert len(modules)==301
counts=Counter()
manifest=[]
edges={}
def emit(m,s,kind):
    data=s.encode()
    with (out/(m+'.lean')).open('xb') as f:
        f.write(data)
    manifest.append(f'{sha256(data).hexdigest()} {m}\n')
    counts[kind]+=len(data)
    counts['reports']+=s.count('#print axioms ')
    deps=re.findall(r'^import (\w+)',s,re.M)
    assert not set(deps)&modules,(m,set(deps)&modules)
    edges[m]=set(deps)

def report(s):
    result=[]
    names=[]
    for l in s.splitlines():
        if l.startswith('#print axioms '):
            continue
        if l.startswith('theorem '):
            names.append(l.split()[1])
        if l=='end' or l.startswith('end '):
            result.extend('#print axioms '+name for name in names)
            names=[]
        result.append(l)
    assert not names
    return '\n'.join(result)+'\n'

for q,ts in tags.items():
    gen=f'Uniform2754ChainCompactHighQ{q}'
    old=(root/(gen+'.lean')).read_text()
    specs=[]
    for t in ts:
        b,u=re.fullmatch(r'Q\d+B(\d+)(?:U(\d+))?',t).groups()
        b=int(b)
        prev=f'terminal {q}' if b==10 else f'output {b+1} sQ{q}B{b+1}'
        specs.append(f'def s{t} : Sheet := (eval% buildFast {u or 16} {b} {q} {10 if q==44 else 8} ({prev}))')
    assert specs==[l for l in old.splitlines() if l.startswith('def ')]
    emit(gen+suf,old.replace('.Compact.Generated','.Compact.PackedCandidate'),'generators')

starts=(root/(p+'Caps.lean')).read_text().split('def startsAt')[1]
for m in sorted(modules):
    kind='data' if m.endswith('Data') else 'entry' if m.endswith('Entry') else 'checks'
    path=(Path('src') if kind=='checks' else root)/(m+'.lean')
    s=path.read_text()
    counts['old'+kind]+=len(s.encode())
    s=re.sub(r'^import (\w+)$',lambda a:a[0]+(suf if a[1] in modules else ''),s,flags=re.M)
    if kind=='data':
        t=m[len(p):-4]
        name='Compact.PackedCandidate.s'+t
        n=6 if 'B1U' in t else 54
        assert list(map(int,re.findall(r'^  \| (\d+) =>',s,re.M)))==list(range(n))+list(range(6))
        gen='Uniform2754ChainCompactHigh'+t[:3]+suf
        s=s.replace(p+'TailCap',gen)
        s=s[:s.index('def localWords')]+f'''def localWords (i : Nat) := {name}.1[i]?.getD 0
def tailWords (i : Nat) := {name}.2.1[i]?.getD 0
def wideWord := {name}.2.2

'''+s[s.index('def output'):]
    elif kind=='entry':
        q=int(m[len(p)+1:len(p)+3])
        s='import '+p+'Caps\n'+s
        s=s.replace('set_option maxHeartbeats',f'open {caps} (startsAt)\nnoncomputable section\nset_option maxHeartbeats')
        s=s.replace('\nend Alias29','\nend\nend Alias29')
        for k,u in enumerate([16,32] if q==30 else [16,32,64]):
            literal=re.search(rf'\| {k},{q} => (\[.*?\])',starts)[1]
            assert f'def starts{u} : List Nat := '+literal in s
            s=s.replace(literal,f'startsAt {k} {q}')
    emit(m+suf,report(s),kind)

list(TopologicalSorter(edges).static_order())
reach=set()
todo=[p+'DuoSchedule'+suf]
while todo:
    m=todo.pop()
    if m in reach or m not in edges:
        continue
    reach.add(m)
    todo.extend(edges[m])
assert reach==set(edges)
print(len(reach),counts)
print(sha256(''.join(sorted(manifest)).encode()).hexdigest())
