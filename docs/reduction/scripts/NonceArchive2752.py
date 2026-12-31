"""Separate timings confirmed by source hash from module-name proxies."""
from pathlib import Path
import sys,hashlib
from collections import defaultdict,Counter
def rows(i,h):
    data=Path(sys.argv[i]).read_bytes()
    assert hashlib.sha256(data).hexdigest()==h
    return list(map(str.split,data.decode().splitlines()))
table=rows(1,"b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da")
source=dict(rows(2,"d86549aa9a1027e1f0f057405543f83c1f49348447ce1d1e8360f01a639e4909"))
old={m for m,h,g,u,s,v,*_ in table if u=="-1"}
blind={m for m,h,g,u,s,v,*_ in table if u==v=="-1"}
allnames={r[0] for r in table}
assert (len(allnames),len(old),len(blind))==(10380,8938,8228)
byname=defaultdict(list)
byhash=defaultdict(list)
fail=defaultdict(set)
counts=Counter()
for l in open(sys.argv[3]):
    m,j,a,b,state,u,s,r,n=l.split()
    counts[state]+=1
    if state!="ok":
        fail[m].add(state)
        continue
    h=a if a!="-" else b
    item=(int(u)+int(s),int(u),int(s),j,int(r),m,h,a!="-",int(n))
    byname[m].append(item)
    if h!="-":byhash[h].append(item)
def choose(m):
    h=source.get(m)
    if h and byhash[h]:
        same=[r for r in byhash[h] if r[5]==m]
        if same:return "exact",min(same)
        return "renamed",min(byhash[h])
    if byname.get(m):return ("noSource" if not h else "different"),min(byname[m])
    return ("failed" if fail[m] else "none"),None
best={m:choose(m) for m in allnames}
print(counts,len(byname),len(byhash))
for ms in (allnames,old,old-blind,blind):
    print(len(ms),Counter(best[m][0] for m in ms))
for cat in ("exact","renamed","noSource","different"):
    xs=[x for m,(c,x) in best.items() if m in blind and c==cat]
    print(cat,len(xs),sum(r[0] for r in xs),sum(max(0,r[1]-300)+max(0,r[2]-640) for r in xs),max([r[4] for r in xs],default=0),sum(r[7] for r in xs),sum(r[8]!=1 for r in xs))
import csv
graph={r["module"] for r in csv.DictReader(open(sys.argv[4]),delimiter="\t")}
assert allnames<=graph and len(graph)==12075
print("wide",len(graph&byname.keys()),"of",len(graph))
with open(sys.argv[5],"x") as report,open(sys.argv[6],"x") as extra:
    print("module","cohort","evidence","job","logModule","userCs","systemCs","rssBytes","timers","buildManifest","observedSHA256","targetSHA256","exceptions",sep="\t",file=report)
    for m in sorted(graph):
        cohort="unknown" if m in blind else "added" if m in old else "original" if m in allnames else "other"
        state,x=best.get(m,choose(m))
        if m not in allnames and x:state="outsideTable"
        details=["-"]*8
        if x:
            c,u,s,j,r,name,h,manifest,n=x
            details=[j,name,u,s,r,n,int(manifest),h]
            if state=="exact" and m in blind:
                print(m,c,u,s,r,file=extra)
        print(m,cohort,state,*details,source.get(m,"-"),",".join(sorted(fail[m])) or "-",sep="\t",file=report)
print("exceptions",Counter(tuple(sorted(fail[m])) for m in blind if best[m][0]=="failed"))
print("groups",Counter((g,best[m][0]) for m,h,g,*_ in table if m in blind))
for f in sys.argv[5:7]:print(hashlib.sha256(Path(f).read_bytes()).hexdigest())
print("totals",sum(x[1] for m,(c,x) in best.items() if m in blind and c=="exact"),sum(x[2] for m,(c,x) in best.items() if m in blind and c=="exact"))
