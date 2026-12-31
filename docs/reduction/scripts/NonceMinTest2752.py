"""Audit matched module source, process times and named axiom reports for mintest1."""
from collections import Counter
from decimal import Decimal
from pathlib import Path
from statistics import median
import csv
import hashlib
import json
import re
import runpy
import subprocess
import sys

base, builds, out = map(Path, sys.argv[1:4])
control = sys.argv[4] if len(sys.argv)>4 else None
job = "P-20261231T063006-primary-mintest1"
rev = "f9d2b4ebb5fd92237ad64dcdc8a64a9801c2627b"
main = "7eb47ddebe0ef098ff0499388ae765d7e6012c25"
control_rev = "959def9a3463801e01f2e5fbb136530dc1d9458b"
marker = b"-- probe mintest 1231\n"
modules = "Alias29Fees Alias29Sections Alias29Images Alias29WaveGaps Short2755 Match_CodeWBase Alias29Blocks Uniform2754FinalPStrong Uniform2754PairedLowVector Uniform2752FinalPProductCell17_16Data".split()
parse = runpy.run_path(str(Path(__file__).with_name("NoncePairMeasurement2752.py")))["parse"]

def source(ref, m):
    return subprocess.check_output(["git", "-C", base, "show", ref+":src/"+m+".lean"])

def commands(src):
    return re.findall(r"(?m)^#print axioms (\S+)", src.decode())

def reports(log):
    hits = re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", log)
    return [(name, tuple(sorted(x.strip() for x in uses.split(",") if x.strip()))) for name,uses in hits]

def inspect(folder, m, expected, arm):
    path = folder/(m+".log")
    if not path.is_file():
        return None
    src = path.with_suffix(".lean")
    if not src.is_file():
        return None
    raw = src.read_bytes()
    if raw != expected:
        if arm=="history":return None
        raise ValueError((folder.name,m,"unexpected source"))
    manifest = folder/"MANIFEST.tsv"
    if not manifest.is_file():return None
    with manifest.open() as f:
        row = next((r for r in csv.DictReader(f, delimiter="\t") if r["module"]==m),None)
    if not row or row["state"]!="build" or row["sha256"]!=hashlib.sha256(raw).hexdigest():
        return None
    log = path.read_text(errors="replace")
    times = parse(log)
    buildlog = folder/"build.out"
    rc = re.search(r"(?m)^"+re.escape(m)+r" rc (-?\d+)",buildlog.read_text(errors="replace")) if buildlog.is_file() else None
    if not times or not path.with_suffix(".olean").is_file() or (rc and int(rc[1])):
        return None
    u,s,c,t,rss,_,_ = times
    ax = reports(log)
    queries = commands(expected)
    if Counter(n.split(".")[-1] for n,_ in ax)!=Counter(queries):
        raise ValueError((m,folder.name,"axiom query mismatch",queries,ax))
    for n,used in ax:
        if set(used)-{"propext","Classical.choice","Quot.sound"}:
            print(m,"unexpected axiom",n,used)
    return dict(job=folder.name,user=u,sys=s,cpu=c,real=t,rss=rss,axioms=ax)

def done(key, sha=None):
    p=builds.parent/"done"/(key+".json")
    if not p.is_file():
        for d, label in (("bad","rejected"),("withdrawn","withdrawn"),("incoming","queued"),("running","running")):
            if (builds.parent/d/(key+".json")).is_file():
                return label
        return "unknown"
    meta=json.loads(p.read_bytes())
    if sha and meta["sha"]!=sha:raise ValueError(key)
    return meta["result"]

jobs=sorted(f for f in builds.iterdir() if f.is_dir() and not f.name.endswith(".scan") and f.name!=job and f.name!=control)
print(job,done(job,rev))
if control:print(control,done(control,control_rev))
delta=Decimal(0)
pairs=0
with out.open("x") as dest:
    for m in modules:
        old=source(main,m)
        small=source(rev,m)
        if old!=source(rev+"^",m) or not small.endswith(b"-- probe mintest 1231\n"):raise ValueError(m)
        dropped=sorted((Counter(commands(old))-Counter(commands(small))).elements())
        for q in dropped:
            pattern=r"(?m)^(theorem|def) +"+re.escape(q)+r"\b"
            kind,=re.findall(pattern,old.decode())
            hits=[line.strip() for line in small.decode().splitlines() if re.search(r"\b"+re.escape(q)+r"\b",line)]
            if hits and (m,q,hits)!=("Alias29Images","sizes",["sizes := { signature := 2755 },"]):
                raise ValueError(("review surviving mention",m,q,hits))
            print("removed",m,kind,q)
        if control:
            obs=inspect(builds/control,m,old+marker,"control")
            baseline=[obs] if obs else []
        else:
            baseline=[r for f in jobs if (r:=inspect(f,m,old,"history"))]
        measured=inspect(builds/job,m,small,"test")
        cpu=median([Decimal(r["cpu"])/100 for r in baseline]) if baseline else None
        test=Decimal(measured["cpu"])/100 if measured else None
        status="unpaired"
        if baseline and measured:
            pairs+=1
            delta+=test-cpu
            retained=Counter(measured["axioms"])
            expected=[Counter((n,u) for n,u in r["axioms"] if n.split(".")[-1] in commands(small)) for r in baseline]
            status="changed" if any(a!=retained for a in expected) else "match" if retained else "no retained queries"
        data=dict(module=m,sourceBytes=[len(old),len(small)],queries=[commands(old),commands(small)],removed=dropped,
                  baseline=baseline,minified=measured,status=status)
        print(json.dumps(data,sort_keys=True),file=dest)
        print(m,len(old),len(small),len(commands(old)),len(commands(small)),len(baseline),cpu,test,status)
print("pairs",pairs,"CPU delta",delta if pairs else "unavailable")
print("SHA256",hashlib.sha256(out.read_bytes()).hexdigest())
