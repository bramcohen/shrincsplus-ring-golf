"""Read the pinned StepCensus2752 on stdin and check measurement assignments."""
from collections import Counter
import sys

assert __debug__

expected = {'2.7':'G3.1','2.8':'G3.1','2.9':'G3.1','3.6':'G2',
            '6.8':'G4–6','7.10':'G7','10':'G0','11':'G0','12':'G0'}
rows={}
for line in sys.stdin:
    if not line.startswith('| '): continue
    fields=[v.strip() for v in line.strip().split('|')[1:-1]]
    if not fields[0].split('.')[0].isdigit() or len(fields)<14: continue
    assert fields[-6] in ('proof','measurement')
    assert len(fields) in (14,17)
    key=fields[0]
    assert key not in rows
    rows[key]=fields
counts=Counter()
groups=Counter()
for key,r in rows.items():
    cls=r[-6]
    s=int(r[3])
    counts[cls,s]+=1
    assert 0<=s<=6
    if cls=='measurement':
        assert 'MeasurementProtocol2752.md' in r[7] and s==2
        p=key.split('.')
        k=p[0] if int(p[0])>=10 else '.'.join(p[:2])
        groups[k]+=1
        assert 'MeasurementProtocol2752.md) '+expected[k] in r[7]
    seen=set()
    while key!='0':
        assert key not in seen
        seen.add(key)
        key=rows[key][2]
print(len(rows),[counts['proof',i] for i in range(7)],counts['measurement',2])
for k in sorted(groups):print(k,groups[k])
