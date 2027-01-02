"""Identify report lines for review after pruning. Read only."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,re,sys

root=Path(sys.argv[1])
raw=(root/'dead3.json').read_bytes()
assert sha256(raw).hexdigest() in {
    '96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67',
    '26e7ea63a93deed238d06639aa3022415a8e86888373e9a69e41cdf97903260c'}
dead=json.loads(raw)['dead']
counts=Counter()
seen=[]
checked=0
digest=sha256()
for tree in ['src','xsrc']:
    for p in sorted((root/'dtree'/tree).glob('*.lean')):
        tag=re.fullmatch(r'Uniform2752FinalPProductCell(\d+)_(\d+)Data',p.stem)
        if tag and int(tag[1])>=9:
            terms=re.findall(r'(?m)^#print axioms (\S+)$',p.read_text())
            t='_'.join(tag.groups())
            assert terms==['step_ok_all','hOe'+t,'receipt'+t]
            checked+=1
        if p.stem not in dead:
            continue
        names={n for n,_,_ in dead[p.stem]}
        hits=0
        for i,line in enumerate(p.read_text().splitlines(keepends=True),1):
            match=re.fullmatch(r"[ \t]*#print axioms ([\w.'!?]+)\s*",line)
            if not match:
                continue
            t=match[1]
            candidates=sorted(x for x in names if x==t or x.endswith('.'+t))
            if not candidates:
                continue
            record='\t'.join([tree,p.name,str(i),t,*candidates])+'\n'
            digest.update(record.encode())
            seen.append((tree,p.name,t,candidates))
            if '--list' in sys.argv:
                print(record,end='')
            counts[tree,'lines']+=1
            counts[tree,'bytes']+=len(line.encode())
            if len(candidates)>1:
                counts[tree,'ambiguous']+=1
            hits+=1
        if hits:
            counts[tree,'files']+=1
print(sorted(counts.items()),digest.hexdigest(),file=sys.stderr)
assert checked==37
assert seen==[('src','CoverageRun.lean','run',['Alias29.U2752.VerifyCoverage.run'])]
s=(root/'dtree/src/CoverageRun.lean').read_text()
inside=s.split('namespace Inline',1)[1].split('end Inline',1)[0]
assert inside.index('theorem run ') < inside.index('#print axioms run')
