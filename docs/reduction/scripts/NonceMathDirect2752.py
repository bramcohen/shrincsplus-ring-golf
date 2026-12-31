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
found={}
for job in sorted(builds.iterdir()):
    key=job.name.removeprefix("P-")
    if not re.match(r"\d{8}T\d{6}-",key) or key[:15]>="20261231T044000":continue
    if not (builds.parent/'done'/(job.name+'.json')).exists():continue
    for m in sorted(direct-found.keys()):
        src=job/(m+".lean")
        if src.is_file() and src.read_bytes()==t[m] and src.with_suffix(".ilean").is_file():
            found[m]=job.name


j=found
assert j.keys()==direct
uses={}
tactics={}
for m in sorted(direct):
    d=json.loads((builds/j[m]/(m+".ilean")).read_bytes())
    uses[m]=sorted((a['m'],a['n']) for k in d["references"] if (a:=json.loads(k).get("c",{})).get("m","").startswith("Mathlib."))
    tactics[m]=sorted(set(re.findall(r"\b(?:ring(?:_nf)?|linarith|nlinarith|positivity|norm_num|field_simp|interval_cases|gcongr|exact_mod_cast|push_cast|norm_cast|fun_prop|fin_cases|filter_upwards|by_contra|aesop|omega|eval%|simp_all|decide|ext|convert|split_ifs|rintro|rcases|obtain|choose|nontriviality|apply_fun|grind|tauto|bound|polyrith|linear_combination|group|abel|module|sorry)(?!\w)",t[m].decode())))

def direction(m):
    ns={n for _,n in uses[m]}
    if m=="Uniform2752FinalPProductRankCertCore":return "Move Eval to eval% users"
    if m=="Uniform2754RimArithmeticDefCore":return "Use Nat Int spelling and move tactic imports to children"
    if m=="Fraction":return "Replace ring by Nat distributivity and restore imports at children"
    if not ns:return "Audit syntax and tactic consumers before sinking imports"
    if all(n.startswith("List.") for n in ns):return "Local List lemmas via induction or Std"
    if m=="Alias29Rv":return "Local monad lemma or inherited via ShrincsGolf"
    if m in {"Alt130","Alt131","Alt131Long","Short2755","Signing2755","Alias29HeaderNumeric","Uniform2754HighSourcePolynomial"}:
        return "Core order plus local recursion and bridge for combinatorial functions"
    if m in {"ExtractWindow","UnpackSpec"}:return "Inspect specialization to Core Nat power lemmas"
    if any(n.startswith(("ZMod","Polynomial","Real.","ENNReal","MeasureTheory")) for n in ns):
        return "Retain specialized library and isolate proof clients"
    if any(n.startswith(("Fintype","Finset","Equiv")) for n in ns):
        return "Retain finite algebra or split data definitions from sums and proofs"
    return "Retain algebra or tactic imports pending specialization audit"
with open(sys.argv[3],"x") as w:
    print("module","job","directMathlib","references","lexicalHints","advice","otherRoute","exclusive","downstream",sep="\t",file=w)
    for m in sorted(direct):
        print(m,j[m]," ".join(d for d in g[m] if d.startswith("Mathlib")),
              " ".join(a+"#"+n for a,n in uses[m])," ".join(tactics[m]),direction(m),other[m],
              sum(x=={m} and not other[y] for y,x in roots.items()),sum(m in x for x in roots.values()),sep="\t",file=w)
print(len(j),sum(map(len,uses.values())),Counter(map(direction,direct)))
print(Counter((bool(roots[m]),x) for m,x in other.items()))
print(Counter(next(iter(x)) for m,x in roots.items() if len(x)==1 and not other[m]).most_common(10))
packs=[]
for f,h in zip(sys.argv[4:6],["35d9502a11668071f759db0a8b1551c834183ddb9a8516be8fc5cd70d90cf97f","fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce"],strict=True):
    data=Path(f).read_bytes()
    assert hashlib.sha256(data).hexdigest()==h
    size={}
    reach={}
    for line in data.decode().splitlines():
        k,_,_,_,n,ps,ms=line.split("\t")
        size[k]=int(n)
        reach[k]=set(ms.split()).union(*(reach[d] for d in ps.split()))
    print(len(size),1000-len(size),sum(size.values()),max(size.values()),2**23-max(size.values()),sum(n>2**23 for n in size.values()))
    packs.append(reach)
def price(root,keep):
    assert root in keep
    affected={m for m in keep if roots[m]=={root} and not other[m]}
    assert affected==keep
    affectedNext=set()
    now={}
    for m,ds in g.items():
        r=max([0]+[now[d] if d in g else via(d) for d in ds if not(m==root and d.startswith("Mathlib"))])
        if m not in keep and any(d in keep for d in ds):
            affectedNext.add(m)
            r=2
        now[m]=r
    lost={m for m in roots if roots[m] and now[m]!=2}
    assert lost==keep
    imports=[d for d in g[root] if d.startswith("Mathlib")]
    for reach in packs:
        print('bundle',len(reach),sum(bool(ms&keep) for ms in reach.values()),sum(bool(ms&keep) and not (ms&affectedNext) for ms in reach.values()))
        for k,ms in reach.items():
            if ms&keep and not ms&affectedNext:
                print(k,len(ms),len((ms&direct)-keep),sorted((ms&direct)-keep)[:2])
    n=sum(len("import "+d+"\n") for d in imports)
    print(root,len(keep),len(affectedNext),n*(len(affectedNext)-1),sum(len(t[m]) for m in keep))
a="Uniform2752FinalPProductRankCert"
b="Uniform2754RimArithmetic"
price(a+"Core",{a+k for k in ("Core","KGroups","KCornerGen","KFastStep")})
price(b+"DefCore",{b+"DefCore",b+"Guard"})
price("Fraction",{"Fraction"})
