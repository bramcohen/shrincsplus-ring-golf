"""Check PC and residual projected work against WF364's precedence constraints."""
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
def project(flat=False):
    weights={}
    for group in (added,ctx['sign'].keys()-added,ctx['R'],fixed.keys()):
        X=live&group
        seen=X&meas.keys()
        mean=58 if flat else sum(map(body,seen))/len(seen)
        weights.update({m:body(m) if m in seen else mean for m in X})
    assert weights.keys()==live
    return weights
products=read(sys.argv[6],"cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8")
rows=[r for r in csv.DictReader(products,delimiter="\t") if r["retained"]=="1"]
def label(m):
    return "shared" if not re.search(r"Cell\d",m) else "guard" if m.endswith("StepG") else "steps" if "Step" in m else "data"
bills={"shared":8930.18,"guard":3199.815,"steps":1704.795+5372.37+6270.80,"data":1974.12}
print("PC less adapters",sum(bills.values()))
pc={}
for k,b in bills.items():
    samples={r["module"]:float(r["cpu"]) for r in rows if label(r["module"])==k}
    pc.update({m:100*b*v/sum(samples.values()) for m,v in samples.items()})
assert not pc.keys()&live

sched=read(sys.argv[7],"35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f")
packs={};deps={};peak={};rev={}
for line in sched:
    key,start,end,rss,size,pre,names=line.split("\t")
    packs[key]=names.split()
    peak[key]=int(rss)
    deps[key]=pre.split()
    rev.update(dict.fromkeys(packs[key],key))
assert pc.keys()<=rev.keys() and live<=rev.keys()
cap=int(20.875*2**30)
def schedule(weights):
    times={k:940+sum(weights.get(m,0) for m in members) for k,members in packs.items()}
    rank=times.copy()
    for k in reversed(packs):
        for p in deps[k]:
            assert p<k
            rank[p]=max(rank[p],times[p]+rank[k])
    pending=set(packs)
    running={}
    done=set()
    t=0
    while pending or running:
        while len(running)<2:
            budget=cap-sum(peak[k] for k in running)
            ready=[k for k in pending if peak[k]<=budget and done.issuperset(deps[k])]
            if not ready:break
            k=min(ready,key=lambda j:(-rank[j],j))
            pending.remove(k)
            running[k]=t+times[k]
        t=min(running.values())
        for k in list(running):
            if running[k]==t:
                done.add(k)
                del running[k]
    print("schedule",round(sum(times.values())/100,2),round(max(rank.values())/100,2),round(t/100,2),round(sum(times.values())/(2*t),5),round((2*t-sum(times.values()))/100,2))
    print("top",sorted(((round(v/100,2),k) for k,v in times.items()),reverse=True)[:5])
for flat in (False,True):
    schedule(project(flat)|pc)
graph=ctx['g']
assert rev.keys()==graph.keys()
print("scalar latest parents",[(m,sorted(set(rev[q] for q in graph[m]))[-2:]) for m in pc if 'ScalarCells' in m])
rawpacks=packs.copy();rawpeak=peak.copy()
def split_jobs(test):
    global packs,deps,peak
    packs={};peak={}
    for k,ms in rawpacks.items():
        n=0
        for m in ms:
            if test(m):
                n+=1
                packs[k+f".{n:03d}"]=[m]
                n+=1
            else:
                packs.setdefault(k+f".{n:03d}",[]).append(m)
    assign={m:k for k,b in packs.items() for m in b}
    deps={k:sorted({assign[q] for m in b for q in graph[m] if assign[q]!=k}) for k,b in packs.items()}
    peak={k:rawpeak[k[:4]] for k in packs}
    print("blocks",len(packs))
    for flat in (False,True):
        schedule(project(flat)|pc)

for threshold in [20000]:
    print("isolate",sorted(m for m in pc if label(m)=="shared" and pc[m]>=threshold))
    split_jobs(lambda m:m in pc and label(m)=="shared" and pc[m]>=threshold)
