"""Reconcile FullRoute. Optional arguments are the pack41 members, scope directory and roles."""
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ref = 'd36296ba6be5f047c924bc1e45b2aab759bc0c63'
source = subprocess.check_output(['git','show',ref+':docs/reduction/scripts/FullRoute2752.py'])
out = subprocess.check_output([sys.executable,'-I','-B','-'],input=source)
assert sha256(out).hexdigest()=='f72f50efd5d08cef040b5febd5d95ed05c8611ee9a16a9d8510edb3e02ac4553'
rows = {k:int(v) for k,_,v,_ in (r.split() for r in out.decode().splitlines()[:16])}
assert sum(rows.values()) == 35110484
rows['Replay'] += 247485
rows['Replay'] += 29956-213624
rows['Reduction'] -= 48210 + 9033 + 7160
rows['Programs'] -= 68697
rows['OtherFTS'] -= 11633
rows['Interior'] += 25803-65286
rows['Front'] += 126074+16332+11995+2197-270961-299585-167832
assert sum(rows.values()) == 34408305
for i,(name,cost) in enumerate(sorted(rows.items(),key=lambda t:-t[1]),1):
    print(i,name,cost,cost-(126096 if name=='Front' else 0))
print('route',sum(rows.values()),sum(rows.values())-126096)
print('gap',sum(rows.values())-2**25,sum(rows.values())-126096-2**25)
if len(sys.argv)>1:
    members,scope,roles=map(Path,sys.argv[1:])
    assert sha256(members.read_bytes()).hexdigest()=='9f4811ce12a27fec0960cf9b7438abf38d46c80b6d8ff7c4760aa922a7877233'
    total, rim = Counter(),Counter()
    prefix='Uniform2754Rim'
    with members.open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            k=row['origin']
            if k=='nested':
                continue
            total[k]+=int(row['bytes'])
            total['files']+=1
            if row['module'].startswith(prefix):
                rim[k]+=int(row['bytes'])
                rim['files']+=1
    assert total==dict(src=47039339,extra=361725948,files=9194)
    assert rim==dict(src=560403,extra=360046054,files=771)
    print('raw',total,rim)
    entries=[r.split() for r in roles.read_text().splitlines() if r.startswith('plan '+prefix)]
    assert all(r[4]=='count' for r in entries)
    raw=sum((scope/'hand-src'/(r[1]+'.lean')).stat().st_size for r in entries)
    assert (len(entries),raw,sum(int(r[3]) for r in entries))==(15,1958539,141441)
    name=prefix+'ArithmeticEndExact78Closed2752'
    assert (scope/'hand-src'/(name+'.lean')).stat().st_size==1917126
    assert [int(r[3]) for r in entries if r[1]==name]==[113086]
    print('replaced Rim',len(entries),raw,141441)
