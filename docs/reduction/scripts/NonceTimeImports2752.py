"""Generate per-module direct-import and recorded-reference frontiers from archived data."""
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

from collections import defaultdict
import json
metrics=read(sys.argv[6],"c2ff493ad80f4f973b932bfd817091e1e2ef90727d9f04a729b6bacf6309ed9b")
prefix=Path(sys.argv[3])
G=ctx["g"]
order=ctx["order"]
assert len(order)==12075 and set(G)==set(order)
ids={m:i for i,m in enumerate(order)}
def bit(m):return 1<<ids[m]
def mask(names):
    return sum(bit(m) for m in set(names))
def members(a):
    while a:
        v=a&-a
        yield order[v.bit_length()-1]
        a-=v
def frontier(wanted,reach):
    s=set()
    while wanted:
        m=order[wanted.bit_length()-1]
        s.add(m)
        wanted &= ~(reach[m]|bit(m))
    return s
def close(ds,reach):
    a=0
    for n in ds:a|=reach[n]|bit(n)
    return a
reach={}
red={}
for m in order:
    reach[m]=close(G[m],reach)
    red[m]=frontier(mask(G[m]),reach)
    assert close(red[m],reach)==reach[m]
best={}
for row in metrics:
    m,j,u,s,tr,size,*_=row.split()
    tup=(int(u)+int(s),int(u),int(s),j,int(size))
    best[m]=min(tup,best.get(m,tup))
sizes={m:x[-1] for m,x in best.items()}
refs={}
flags=Counter()
for m,(_,u,s,j,n) in sorted(best.items()):
    f=prefix/j/(m+".ilean")
    d=json.loads(f.read_bytes())
    assert d["module"]==m
    names={r[0] for r in d["directImports"] if r[0] in G}
    if names!=G[m]:
        flags["changed"]+=1
        continue
    used={json.loads(k).get("c",{}).get("m") for k in d["references"]}
    local=(used&G.keys())-{m}
    if mask(local)&~reach[m] or not local:
        flags["unknown"]+=1
        continue
    refs[m]=local
print("reference coverage",len(refs),flags)
# Prefer the matched job sizes. For other names collect a separate same-name proxy.
matched=set(sizes)
proxy={}
for j in sorted({x.split()[1] for x in metrics}):
    for p in (prefix/j).iterdir():
        if p.name.endswith(".olean"):
            m=p.stem
            if m in G and m not in sizes:
                sizes[m]=p.stat().st_size
                proxy[m]=j
print("coverage",len(sizes),len(proxy))

def fmt(ds):return " ".join(sorted(ds))
known=mask(sizes)
observed=mask(matched)
# Weighted bit sums by byte lookup tables.
tables=[]
for i in range(0,len(order),8):
    chunk=order[i:i+8]
    table=[0]
    for m in chunk:table+=[v+sizes.get(m,0) for v in table]
    tables.append(table)
def measure(a):
    return sum(t[v] for t,v in zip(tables,a.to_bytes(len(tables),"little")) if v)
new={}
selected={}
out=["module\toldDirect\tminimalSameReach\toldCount\tknownCount\tknownBytes\treferenceCandidate\tnewCount\tdropped\tknownDropped\tknownDroppedBytes\tobservedDroppedBytes\tselfBytes\tmode"]
for m in order:
    demand=mask(refs[m]) if m in refs else reach[m]
    selected[m]=frontier(demand,new)
    new[m]=close(selected[m],new)
    assert not demand&~new[m] and not new[m]&~reach[m]
    lost=reach[m]&~new[m]
    out.append("\t".join(map(str,(m,fmt(G[m]),fmt(red[m]),reach[m].bit_count(),(reach[m]&known).bit_count(),measure(reach[m]),fmt(selected[m]),new[m].bit_count(),lost.bit_count(),(lost&known).bit_count(),measure(lost),measure(lost&observed),sizes.get(m,"-"),"recorded" if m in refs else "preserve"))))
report="\n".join(out)+"\n"
print("digest",hashlib.sha256(report.encode()).hexdigest())
print("edges",*(sum(map(len,x.values())) for x in [G,red,selected]))
print("names narrowed",sum(new[m]!=reach[m] for m in order),"known saved",sum(measure(reach[m]&~new[m]) for m in refs))
with Path(sys.argv[7]).open("x") as f:f.write(report)
# WF364 as a fixed partition only, without any admission claim.
plan=read(sys.argv[8],"35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f")
packs={r[0]:r[-1].split() for r in (l.split("\t") for l in plan)}
assign={m:k for k,ms in packs.items() for m in ms}
assert assign.keys()==G.keys()
def packed(E):
    anc={}
    for k,ms in packs.items():
        ds={assign[p] for m in ms for p in E[m]}-{k}
        assert all(d<k for d in ds)
        anc[k]=0
        for d in ds:anc[k]|=anc[d]|mask(packs[d])
    return anc
before,after=packed(G),packed(selected)
assert all(not after[k]&~before[k] for k in packs)
print("packed",sum(measure(v) for v in before.values()),sum(measure(v) for v in after.values()),sum(measure(before[k]&~after[k]&observed) for k in packs),sum(before[k]!=after[k] for k in packs))
print("top",sorted([(measure(before[k]&~after[k]),k) for k in packs],reverse=True)[:5])
