"""Test reader body costs on name-disjoint written files and the trace subfamily."""
import sys
from statistics import median
from pathlib import Path
from hashlib import sha256
def records(name,digest):
    b=(Path(sys.argv[1])/name).read_bytes()
    assert sha256(b).hexdigest()==digest
    return [r.split() for r in b.decode().splitlines()]
refs=[r for r in records('refs','302350f2f1bc7ec8e1f7cb590c70f01c01f6d83932184c7f39c7875b24e8ad40') if r[0]=='R']
rows=records('new','07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c')
known={r[1] for r in rows if r[4]=='R' and r[8]!='None'}
def rate(rs):
    z=round(median(int(r[4])/int(r[5]) for r in rs))
    launch=9.4/(16*median(int(r[5]) for r in rs))
    t=round(median(float(r[6])/int(r[5]) for r in rs)+launch,3)-launch
    return t/z
base=rate(refs)
other=[r for r in refs if r[1] not in known]
test=rate(other)
print(len(other),base,test)
for group in ['R','Trace','Warm']:
    choices={'R':('R',''),'Trace':('X','Uniform2754ChainWarmProofTrace'),
             'Warm':('X','Uniform2754ChainWarm')}
    c,p=choices[group]
    a=[r for r in rows if r[4]==c and r[1].startswith(p)]
    measured=[r for r in a if r[8]!='None']
    z=sum(int(r[6]) for r in measured)
    cpu=sum(float(r[8]) for r in measured)
    u=sum(int(r[6]) for r in a)-z
    print(group,len(measured),z,cpu,base*z,test*z,len(a)-len(measured),u,base*u,(cpu/z-base)*u)
    if group=='R':
        assert len(measured)==len(known)==83
        print('fit overlap',len({r[2] for r in measured}&{r[2] for r in refs}))
    else:
        assert not ({r[1] for r in a}&{r[1] for r in refs})
