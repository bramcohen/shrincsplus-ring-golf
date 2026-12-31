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
with open(sys.argv[3],"x") as w,open(sys.argv[4],"x") as ww:
    for i,job in enumerate(sorted(builds.iterdir())):
        if i%100==0:print(i,flush=True)
        key=job.name.removeprefix("P-")
        if not re.match(r"\d{8}T\d{6}-",key) or key[:15]>="20261231T044000":continue
        if not (builds.parent/'done'/(job.name+'.json')).exists():continue
        files={f.name for f in job.iterdir()}
        @lru_cache(None)
        def route(m):
            if m in ext or m.split('.')[0]=="Mathlib":return via(m)
            if m+".lean" not in files:return 1
            with (job/(m+".lean")).open("rb") as f:
                data=f.read(16384)
            ds=header_imports(data.decode(errors="ignore"))
            result=0
            for d in sorted(ds,key=lambda d:d not in ext):
                result=max(result,route(d))
                if result==2:return 2
            if len(data)==16384 and not ds:return 1
            return result
        for f in sorted(files):
            if not f.endswith(".log"):continue
            m=f[:-4]
            if m+".olean" not in files or m+".lean" not in files:continue
            src=(job/(m+".lean"))
            n=src.stat().st_size
            if n>8192 and m not in direct:continue
            data=(job/f).read_bytes()
            values=re.findall(rb"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",data)
            if len(values)!=1 or b"error:" in data or b"error(" in data:continue
            u,s=[round(float(values[0][i])*100) for i in [1,2]]
            if m in direct and src.read_bytes()==t[m] and m+".ilean" in files:print(m,job.name,file=ww)
            if n>8192:continue
            rss=re.findall(rb"(\d+)\s+maximum resident set size",data)
            print(m,job.name,n,route(m),u,s,rss[0].decode() if rss else "-",int(src.read_bytes()==t.get(m)),file=w,flush=True)
