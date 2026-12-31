import sys,subprocess,hashlib,json,re
from pathlib import Path
from collections import Counter,defaultdict
from statistics import median
sys.path.insert(0,str(Path.cwd()/"tools"))
from build import header_imports
ref="7804c3cce72a880fb2c3c1c63c311fa1ca3e8264"
obj={f[:-5].replace("/","."):h for _,_,h,f in map(str.split,subprocess.check_output(["git","ls-tree","-r",ref+":src"],text=True).splitlines()) if f.endswith(".lean") and '/' not in f}
g={}
t={}
roots={}
with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
    def visit(m):
        if m in g:return
        p.stdin.write((obj[m]+"\n").encode())
        p.stdin.flush()
        n=int(p.stdout.readline().split()[2])
        t[m]=p.stdout.read(n)
        assert p.stdout.read(1)==b"\n"
        ds=header_imports(t[m].decode())
        for d in ds:
            if d in obj:visit(d)
        g[m]=ds
        roots[m]=set().union(*(roots[d] for d in ds if d in obj))
        if any(d.split(".")[0]=="Mathlib" for d in ds):roots[m].add(m)
    for m in ["SecurityClose2752","SecurityBands2752"]:visit(m)
    p.stdin.close()
direct={m for m in roots if m in roots[m]}
print(len(g),sum(map(bool,roots.values())),len(direct))
from functools import lru_cache
builds=Path(sys.argv[1])
lib=Path(sys.argv[2]).read_bytes()
assert hashlib.sha256(lib).hexdigest()=="64252688683fd75fbaa9a8380e2c40879b3847edd9ae8c5e9d574bfb3e5b023b"
ext={m:ds for m,a,b,c,*ds in map(str.split,lib.decode().splitlines())}
@lru_cache(None)
def via(m):
    if m.split('.')[0]=="Mathlib":return 2
    if m not in ext:return 1
    return max((via(d) for d in ext[m]),default=0)
other={}
for m,ds in g.items():
    other[m]=max([other[d] if d in g else via(d) for d in ds if d.split('.')[0]!="Mathlib"]+[0])
job=builds/"P-20261229T130444-primary-lowbal1"
def close(start):
    seen=set()
    todo=list(start)
    while todo:
        m=todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(ext[m])
    return seen
budget=close({"Mathlib.Tactic","Mathlib.Data.Nat.Bitwise"})
target={m for m in roots if roots[m]&{"Expand","Alias29PortProb"} and "Uniform2752SpillTail" not in roots[m]}
stats=Counter()
def used(m,job):
    src=job/(m+".lean")
    if not src.exists() or src.read_bytes()!=t[m]:return None
    f=src.with_suffix(".ilean")
    if not f.is_file():return None
    data=json.loads(f.read_bytes())
    stats["exact"]+=1
    stats["bytes"]+=f.stat().st_size
    return {n for k in data["references"] if (n:=json.loads(k).get("c",{}).get("m","")).startswith("Mathlib.")}
need={}
missing=Counter()
outs={}
arch=[f for f in sorted(builds.iterdir(),reverse=True) if re.match(r"(P-)?\d{8}T\d{6}-",f.name) and f.name.removeprefix("P-")[:15]<"20261231T044000" and (builds.parent/"done"/(f.name+".json")).exists()]
unknown=[]
for m,ds in g.items():
    need[m]=set().union(*(need[d] for d in ds if d in g))
    need[m].update(d for d in ds if d in ext and d!="Mathlib")
    if m not in target:continue
    names=used(m,job)
    if names is None:
        for a in arch:
            names=used(m,a)
            if names is not None:break
    if names is None:
        unknown.append(m)
        continue
    rem=names-budget
    if rem:
        missing.update(rem)
        outside=rem-close(need[m])
        if outside:outs[m]=outside
print(len(target),stats,len(missing),missing.most_common(16),len(outs),sorted((m,sorted(v)) for m,v in outs.items()))

for m in sorted(outs):
 print(m,sorted(roots[m]&{"Expand","Alias29PortProb"}),sorted(outs[m]),sorted(g[m])[:4])
print("union",sorted(set.union(*outs.values())))

print("unmatched",len(unknown),sorted(unknown)[:6])
librows=list(map(str.split,lib.decode().splitlines()))
dims={m:tuple(map(int,(a,b,c))) for m,a,b,c,*ds in librows}
def report(ds):return [len(ds)]+[sum(dims[m][i] for m in ds) for i in range(3)]
data=Path(sys.argv[3]).read_bytes()
assert hashlib.sha256(data).hexdigest()=="db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf"
directnames={d for m,*ds in map(str.split,data.decode().splitlines()) for d in ds}
extra=set("Mathlib.Algebra.Order.Chebyshev Mathlib.Analysis.Convex.SpecificFunctions.Basic Mathlib.Data.BitVec Mathlib.Data.NNRat.BigOperators Mathlib.Data.Nat.Choose.Multinomial".split())
assert extra==set.union(*outs.values())
base={"Mathlib.Tactic","Mathlib.Data.Nat.Bitwise"}
delta=close(base|extra)-close(base)
print(report(delta),report(close({"Mathlib"})-close((directnames-{"Mathlib"})|base|extra)))
print(sum(len('import '+m+'\n') for m in extra)+3*len('import Mathlib.Data.BitVec\n'))
print({m:extra&close({m}) for m in extra})
