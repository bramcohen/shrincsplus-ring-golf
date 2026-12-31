"""Price report repair in pruned Product Data modules without changing sources."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import re,sys

root=Path(sys.argv[1])
stats=Counter()
h=sha256()
for path in sorted((root/'mtree/src').glob('Uniform2752FinalPProductCell*Data.lean')):
    m=re.fullmatch('Uniform2752FinalPProductCell([0-9]+)_([0-9]+)Data',path.stem)
    if not m:
        continue
    q,u=map(int,m.groups())
    if q<9:
        continue
    tag=f'{q}_{u}'
    old=(root/'orig/src'/path.name).read_text()
    new=path.read_text()
    h.update(new.encode())
    def names(text):
        return set(re.findall(r'(?m)^(?:theorem|def) (\S+)',text))
    reports=re.findall(r'(?m)^#print axioms (\S+)$',new)
    stale=set(reports)-names(new)
    absent=names(new)-set(reports)
    assert stale<=names(old)
    assert stale=={'roundOffers_Oe'+tag,'cellTableV2_'+tag+'Of','cellTableV2_'+tag,'cellTable'+tag},tag
    assert absent=={'receipt0_'+tag}
    assert names(new)=={'step_ok_all','receipt0_'+tag,'hOe'+tag,'receipt'+tag}
    assert len(reports)==7
    for scope in ['all']+(['chosen'] if (u==16 and 9<=q<=27) or (u==32 and 12<=q<=25) else []):
        stats[scope,'files']+=1
        stats[scope,'old']+=len(new.encode())
        for kind,ns in [('removed',stale),('added',absent)]:
            stats[scope,kind]+=sum(len(f'#print axioms {n}\n'.encode()) for n in ns)
print(stats,h.hexdigest())
assert stats['all','files']==37 and stats['chosen','files']==33
