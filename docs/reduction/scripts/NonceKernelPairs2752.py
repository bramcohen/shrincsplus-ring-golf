"""Compare completed stratified process pairs from the queue without invoking Lean."""
from pathlib import Path
from collections import Counter, defaultdict
import csv, hashlib, json, re, runpy, subprocess, sys

sha = "5a6c407d7a5dbe2c290e1bf5b60402e8667ce20a"
weights = dict(K=55311806, T=46092920, D=9292690, G=2274172)
sizes = dict(K=6, T=5, D=1, G=1)
tags = [c+str(i+1) for c,n in sizes.items() for i in range(n)]
parse = runpy.run_path(str(Path(__file__).with_name("NoncePairMeasurement2752.py")))["parse"]

def source(m):
    return subprocess.check_output(["git","show",sha+":src/"+m+".lean"])

def matching_inputs(tag):
    raw = {}
    for arm in ("Plain","Ktc"):
        m = "Strata"+arm+tag
        raw[m] = source(m)
    p,k = raw.values()
    skip = b"set_option debug.skipKernelTC true\n"
    if k.count(skip)!=1 or p!=k.replace(skip,b"").replace(b"StrataKtc",b"StrataPlain",1):
        raise ValueError(tag)
    return raw

def read(folder,m,raw):
    if (folder/(m+".lean")).read_bytes()!=raw:
        raise ValueError("source mismatch")
    with (folder/"MANIFEST.tsv").open() as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    row,=[r for r in rows if r["module"]==m]
    if row["state"]!="build" or row["sha256"]!=hashlib.sha256(raw).hexdigest():
        raise ValueError("not a fresh exact target")
    output=(folder/"build.out").read_text(errors="replace")
    wrappers=re.findall(r"probe, imports only, not compiled: (\S+)",output)
    if not (folder/(m+".olean")).is_file() or m in wrappers:
        raise ValueError("missing compiled target")
    dependencies={(r["module"],r["sha256"],r["trace"]) for r in rows if r["module"]!=m and r["module"] not in wrappers}
    log=(folder/(m+".log")).read_text(errors="replace")
    times=parse(log)
    if not times or times[4]>=8000000000:
        raise ValueError(("missing timing or excessive peak",times))
    queries=re.findall(r"(?m)^#print axioms +(\S+)",raw.decode())
    lines=re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    if not queries or len(lines)!=len(queries):
        raise ValueError(("incomplete axiom output",len(queries),len(lines)))
    for name,used in lines:
        if not {x.strip() for x in used.split(",") if x.strip()} <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError(("unexpected axiom",name,used))
    return times,dependencies,lines

def summary(pairs):
    weighted=0
    for c in weights:
        available=[v for t,v in pairs.items() if t[0]==c]
        if not available:
            print(c,"no accepted pairs")
            continue
        p,k=map(sum,zip(*available))
        value=1-k/p
        weighted+=weights[c]*value
        print(c,len(available),"/",sizes[c],"CPU",p/100,k/100,"share",f"{value:.4%}")
    if len(pairs)==len(tags):
        p,k=map(sum,zip(*pairs.values()))
        print("sample CPU share",f"{1-k/p:.4%}")
        print("route byte proxy",f"{weighted/sum(weights.values()):.4%}")
    else:print("incomplete, no combined estimate")

def main(root):
    jobs=defaultdict(list)
    for p in sorted((root.parent/"done").glob("*.json")):
        j=json.loads(p.read_bytes())
        if j.get("sha")!=sha:continue
        if len(j.get("probe",[]))!=1:
            print("excluded multi-target job",p.stem)
            continue
        m,=j["probe"]
        if j.get("result")!="PASS":
            print(m,p.stem,"excluded",j.get("result"))
            continue
        jobs[m].append(root/p.stem)
    pairs={}
    for tag in tags:
        values=[]
        for m,raw in matching_inputs(tag).items():
            if len(jobs[m])!=1:
                print(m,"successful jobs",len(jobs[m]))
                continue
            folder,=jobs[m]
            try:
                times,deps,lines=read(folder,m,raw)
            except (OSError,ValueError) as exc:
                print(m,"excluded",exc)
                continue
            print(m,folder.name,"user sys CPU real RSS",*[x/100 for x in times[:4]],times[4],"reports",len(lines))
            for name,uses in lines:print(m,name," ".join(uses.split()) or "none")
            values.append((times,deps,lines))
        if len(values)!=2:continue
        (a,d,l),(b,e,r)=values
        if d!=e or Counter(l)!=Counter(r):
            print(tag,"excluded", "dependencies identical",d==e,"reports identical",Counter(l)==Counter(r))
            continue
        pairs[tag]=(a[2],b[2])
        print(tag,"share",f"{1-b[2]/a[2]:.4%}","same order",l==r)
    summary(pairs)

if __name__=="__main__":main(Path(sys.argv[1]))
