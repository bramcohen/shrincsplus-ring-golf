"""Compare repeated successful records for the same sources on the refreshed inventory."""
import sys, runpy, hashlib, re
from pathlib import Path
from collections import Counter
scripts=Path(sys.argv.pop(5))
for stem,h in [("WholeTime","6c98522a691fe1089cf1023c3779e1ff26176ed2da4de5b2f4b45ba756bcc186"),("WholeBundles","fedf7cc0f3b13a5b7d950002848773367eeea685ee454b040849672c0eaf55c2")]:
    assert hashlib.sha256((scripts/(stem+"2752.py")).read_bytes()).hexdigest()==h
wt=runpy.run_path(str(scripts/"WholeTime2752.py"))
live,cost,index,ctx,fixed,added=[wt[k] for k in "live cost index ctx fixed added".split()]
old=index('cae8a714ff')

import csv
def read(path,digest):
    data=Path(path).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return data.decode().splitlines()
extra=read(sys.argv[5],"2a1e4347006a3d23580e366352ce12c0d29814298e0de9de3e78b4776f581c65")
meas={m:cost[m] for m in live&cost.keys()}
meas.update({m:(int(u),int(s)) for m,c,u,s,r in map(str.split,extra)})
def body(m):
    u,s=meas[m]
    return max(0,u-300)+max(0,s-640)

from collections import defaultdict
obj=ctx["obj"]|{m:h for m,h in old.items() if m in fixed}
sources={m:obj.get(m) for m in meas}
builds=Path(sys.argv[3])
hits=defaultdict(list)

jobs=0

for job in sorted(builds.iterdir()):
    key=job.name.removeprefix("P-")
    if not re.match(r"\d{8}T\d{6}-",key) or key[:15]>="20261231T035900":continue
    if not (builds.parent/'done'/(job.name+'.json')).exists():continue
    jobs+=1
    for name in job.iterdir():
        if not name.name.endswith(".log"):continue
        m=name.stem
        if not sources.get(m):continue

        src=name.with_suffix(".lean")
        if not src.is_file() or not name.with_suffix(".olean").is_file():continue

        text=src.read_bytes()
        if hashlib.sha1(f"blob {len(text)}\0".encode()+text).hexdigest()!=sources[m]:continue
        data=name.read_bytes()
        values=re.findall(rb"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",data)
        if not values or b"error:" in data or b"error(" in data:continue
        u,s=(sum(round(float(t[i])*100) for t in values) for i in [1,2])
        hits[m].append((u+s,u,s,job.name))
report="".join(m+" "+" ".join(map(str,row))+"\n" for m in sorted(hits) for row in sorted(hits[m]))
print("repeat",len(hits),sum(map(len,hits.values())),hashlib.sha256(report.encode()).hexdigest())

assert hashlib.sha256(report.encode()).hexdigest()=="b00ec0388dada517020a444ceda50b4d42dbaec354d688f616c6cea4b92f298f"
assert hits.keys()==meas.keys()
from statistics import median
print("repetitions",Counter(len(x) for x in hits.values()).most_common(7))
pairs=[sorted(x) for x in hits.values() if len(x)>=2]
print("twice",len(pairs))
for i in [0,1,2]:
    changes=[max(x,key=lambda t:t[i])[i]-min(x,key=lambda t:t[i])[i] for x in pairs]
    print(i,sum(changes)/100,median(changes)/100,sorted(changes)[9*len(changes)//10]/100)
print("lower elsewhere",sum(x[0][0]<sum(meas[m]) for m,x in ((m,sorted(x)) for m,x in hits.items())))
for j in [1,2]:
    print("fast v slow",j,sum(x[0][j] for x in pairs)/100,sum(x[-1][j] for x in pairs)/100)

def price(pairs):
    us=sy=0
    for group in (added,ctx['sign'].keys()-added,ctx['R'],fixed.keys()):
        X=live&group
        seen=X&meas.keys()
        w=len(X)/len(seen)/100
        us+=w*sum(max(0,pairs[m][0]-300) for m in seen)
        sy+=w*sum(max(0,pairs[m][1]-640) for m in seen)
    return us,sy
for mode in ['old','min','median','max']:
    selection={m:meas[m] if mode=='old' else sorted(x)[{'min':0,'median':(len(x)-1)//2,'max':-1}[mode]][1:3] for m,x in hits.items()}
    u,s=price(selection)
    print(mode,round(u,2),round(s,2),round(u+s+55084.795204+131.6,2),round(u+s+56187.90246+131.6,2))
