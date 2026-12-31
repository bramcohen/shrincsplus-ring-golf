import sys,csv,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from graphlib import TopologicalSorter
digests=["64252688683fd75fbaa9a8380e2c40879b3847edd9ae8c5e9d574bfb3e5b023b","db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf","2eae5e1e7d0109952dc58d2c02c4b8261f21b049b215a877b225f06f6e6ffab0","35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f","c2ff493ad80f4f973b932bfd817091e1e2ef90727d9f04a729b6bacf6309ed9b"]
for path,h in zip(sys.argv[1:6],digests):assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==h
x={};dims={}
for line in open(sys.argv[1]):
    m,a,b,c,*deps=line.split()
    x[m]=set(deps)
    dims[m]=tuple(map(int,(a,b,c)))
direct={m:set(ds) for m,*ds in map(str.split,open(sys.argv[2]))}
src={r["module"]:r["oldDirect"].split() for r in csv.DictReader(open(sys.argv[3]),delimiter="\t")}
def close(start):
    seen=set();todo=list(start)+["Init"]
    while todo:
        m=todo.pop()
        if m not in seen:seen.add(m);todo.extend(x[m])
    return seen
def report(ds):return [len(ds)]+[sum(dims[m][i] for m in ds) for i in range(3)]
directnames=set.union(*direct.values())
external={m:close({m}) for m in directnames}

import json
from functools import lru_cache
budget=close(directnames-{"Mathlib"})
bundle={m:i for i,ln in enumerate(open(sys.argv[4])) for m in ln.split("\t")[-1].split()}
library=set()
counts=Counter()
best={}
for line in open(sys.argv[5]):
    m,j,u,s,*_=line.split()
    best[m]=min((int(u)+int(s),j),best.get(m,(10**9,)))
@lru_cache(None)
def libused(f):
    d=json.loads(Path(f).read_bytes())
    names={json.loads(k).get("c",{}).get("m") for k in d["references"]}
    return names&x.keys()
for m,(_,j) in sorted(best.items()):
    used=libused(Path(sys.argv[6])/j/(m+".ilean"))
    counts.update(used-budget)
    library|=used
print("extra",len(library-budget),counts.most_common(8))
print("extension",report(close(library|budget)-budget))
main={m for m,ds in direct.items() if "Mathlib" in ds}
print("main",sorted(main))
print("added to tactic",report(close(library|{"Mathlib.Tactic"})-external["Mathlib.Tactic"]))

replace={"Mathlib.Tactic","Mathlib.Data.Nat.Bitwise"}
def ancestors(graph):
    needs={}
    for m in TopologicalSorter(graph).static_order():
        needs[m]=direct.get(m,set()).union(*(needs[d] for d in graph[m]))
    return needs
required=ancestors(src)
pool=defaultdict(set)
for m,(_,j) in best.items():
    if "Mathlib" in required[m]:
        after=close(required[m].difference({"Mathlib"})|replace)
        for z in libused(Path(sys.argv[6])/j/(m+".ilean"))-after:pool[z].add(m)
print("needed fixes",len(pool),Counter({k:len(v) for k,v in pool.items()}).most_common(12))
print("outside",sum(len(ms) for ms in pool.values()))

from statistics import median
@lru_cache(None)
def compare(req):
    before=close(req)
    after=close(req.difference({"Mathlib"})|replace)
    assert after<=before
    return report(before-after)
members={m:{m} for m in src}
def aggr(packs):
    mapping={m:k for k,ms in packs.items() for m in ms}
    needed={}
    seeds={}
    for k,ms in packs.items():
        seeds[k]=set.union(*(direct.get(m,set()) for m in ms))
        parents={mapping[d] for m in ms for d in src[m]}-{k}
        needed[k]=seeds[k].union(*(needed[j] for j in parents))
    freq=Counter(frozenset(v) for v in needed.values() if "Mathlib" in v)
    savings=[0]*4
    for req,n in freq.items():
        savings=[s+n*d for s,d in zip(savings,compare(req))]
    print("count",len(packs),sum(freq.values()),savings)
    return needed
plan={i:ln.split("\t")[-1].split() for i,ln in enumerate(open(sys.argv[4]))}
aggr(plan)
byjob=defaultdict(lambda:[[],[]])
per=[[],[]]
for line in open(sys.argv[5]):
    m,j,u,s,tr,o,l,rss,recl,fault,*_=line.split()
    row=(int(u)/100,int(s)/100,int(rss),int(recl),int(fault))
    i=int("Mathlib" in required[m])
    per[i].append(row)
    byjob[j][i].append(row)
for group in per:print("sample",len(group),list(map(median,zip(*group))))
for minimum in [1,5,10]:
    delta=[]
    for a,b in byjob.values():
        if min(len(a),len(b))>=minimum:
            delta.append([median(y)-median(x) for x,y in zip(zip(*a),zip(*b))])
    print("paired jobs",minimum,len(delta),list(map(median,zip(*delta))))
print("affected matched",sum('Mathlib' in required[m] for m in best))

assert not pool
for m in sorted(main):
    if m.startswith("ReaderPM"):continue
    import subprocess
    body=subprocess.check_output(["git","show","cae8a714ff:src/"+m+".lean"])
    for f in sorted(Path(sys.argv[6]).glob("*/"+m+".ilean")):
        if f.with_suffix(".lean").exists() and f.with_suffix(".lean").read_bytes()==body:
            assert libused(f)<=close(replace)
            print(m,len(libused(f)))
            break
    else:raise AssertionError(m)
print("bytes",report(external["Mathlib"]),report(close(replace)))
print("min savings",report(external["Mathlib"]-close((directnames-{"Mathlib"})|replace)))
with Path(sys.argv[7]).open("x") as w:
    print("module\tviaMathlib\tdroppedNames\tmainBytes\tprivateBytes\tirBytes",file=w)
    for m,v in sorted(required.items()):
        a="Mathlib" in v
        print(m,int(a),*(compare(frozenset(v)) if a else [0]*4),sep="\t",file=w)
print("report",hashlib.sha256(Path(sys.argv[7]).read_bytes()).hexdigest())

assert hashlib.sha256(Path(sys.argv[8]).read_bytes()).hexdigest()=="fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce"
trim={}
for line in open(sys.argv[8]):
    k,_,_,_,_,ps,ms=line.split("\t")
    trim[k]=set().union(*(direct.get(m,set()) for m in ms.split()),*(trim[p] for p in ps.split()))
pools=Counter(frozenset(ds) for ds in trim.values() if 'Mathlib' in ds)
print("trim",len(trim),sum(pools.values()),[sum(n*compare(v)[i] for v,n in pools.items()) for i in range(4)])
