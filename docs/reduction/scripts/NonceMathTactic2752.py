import sys,csv,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from graphlib import TopologicalSorter
digests=["64252688683fd75fbaa9a8380e2c40879b3847edd9ae8c5e9d574bfb3e5b023b","db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf","2eae5e1e7d0109952dc58d2c02c4b8261f21b049b215a877b225f06f6e6ffab0","03530cddf1121b933312069dcc50d2ad1c488dd308058d9c8383054ada349a0c","c2ff493ad80f4f973b932bfd817091e1e2ef90727d9f04a729b6bacf6309ed9b"]
for path,h in zip(sys.argv[1:4],digests):assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==h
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



from itertools import combinations
full={m for m,ds in direct.items() if "Mathlib" in ds}
tac={m for m,ds in direct.items() if "Mathlib.Tactic" in ds}
both=full|tac
assert not any("Mathlib.Tactic" in external[d] for d in directnames-{"Mathlib","Mathlib.Tactic"})
print(sorted(tac))
for f in sorted(Path(sys.argv[4]).glob("Frontier.*.tsv")):
    reach={}
    for line in f.read_text().splitlines():
        k,_,_,_,ps,ms=line.split("\t")
        reach[k]=(set(ms.split())&both).union(*(reach[p] for p in ps.split()))
    only=Counter(frozenset(v&tac) for v in reach.values() if v&tac)
    def gain(r):return sum(n for s,n in only.items() if s<=r)
    print(len(reach),sum(only.values()),sum("Alt131" in v for v in reach.values()),[max(gain(set(p)) for p in combinations(tac,j)) for j in range(1,7)])
    if len(reach)==189:
        for s,n in only.items():print(n,sorted(s))
        print("pair",sum(v&full and v&full<={"Expand","Alias29PortProb"} and "Alt131" in v for v in reach.values()))

pilot={"Expand","Alias29PortProb"}
patch={"Alias29Gate":"Data.BitVec","Alias29Scan":"Data.BitVec","Alias29SearchMoment":"Data.BitVec","Uniform2754CallsCell":"Data.BitVec","Alias29PortGeo":"Analysis.Convex.SpecificFunctions.Basic","Uniform2752FinalPProductPairsV2":"Data.NNRat.BigOperators","Uniform2754OrdinaryHistoryProbeMiddle":"Data.Nat.Choose.Multinomial","Uniform2754OutsideTripleResidualScreen":"Algebra.Order.Chebyshev"}
sets={}
who={}
for line in (Path(sys.argv[4])/"Frontier.189.tsv").read_text().splitlines():
    k,_,_,_,ps,ms=line.split("\t")
    who[k]=(set(ms.split())&both).union(*(who[p] for p in ps.split()))
    sets[k]=set().union(*(sets[p] for p in ps.split()),*(direct.get(m,set()) for m in ms.split()))
    sets[k].update("Mathlib."+patch[m] for m in ms.split() if m in patch)
    sets[k].add("Mathlib.Data.Nat.Bitwise")
bags=Counter(frozenset(ds) for k,ds in sets.items() if who[k]&full<=pilot)
savings=Counter()
for ds,n in bags.items():
    saved=close(ds-{"Mathlib"})-close(ds-{"Mathlib","Mathlib.Tactic"})
    savings[tuple(report(saved))]+=n
print("conditional ceilings",savings)
print("aggregate", [sum(n*s[i] for s,n in savings.items()) for i in range(4)])
