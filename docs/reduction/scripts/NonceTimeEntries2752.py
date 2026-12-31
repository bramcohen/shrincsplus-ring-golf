"""Enumerate direct external names on the frozen graph without running Lean."""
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

import subprocess,re
from collections import defaultdict,Counter
sys.path.insert(0,str(Path.cwd()/"tools"))
from build import header_imports
graph=ctx["g"]
order=ctx["order"]
sources=index('315d20a4c')|index('6263f64d0')|ctx['obj']|{m:h for m,h in old.items() if m in fixed}
inputs=defaultdict(set)
for f in subprocess.check_output(["git","diff","--name-only","9b5586cc3","6263f64d0","--","src"],text=True).splitlines():
    if f.endswith(".lean") and f[4:-5] in fixed:
        sources[f[4:-5]]=subprocess.check_output(["git","rev-parse","6263f64d0:"+f],text=True).strip()
with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    for m in sorted(graph.keys()&sources.keys()):
        proc.stdin.write((sources[m]+"\n").encode())
        proc.stdin.flush()
        n=int(proc.stdout.readline().split()[2])
        data=proc.stdout.read(n)
        assert proc.stdout.read(1)==b"\n"
        inputs[m]={k for k in header_imports(data.decode()) if k.partition('.')[0] in ("Mathlib","Lean","Init","Std","Batteries","Aesop","Qq","Plausible","ProofWidgets","ImportGraph","LeanSearchClient","ShrincsGolf","ShrincsGolfCandidate","VCVio","RiscvZkvm")}
    proc.stdin.close()
print("sources",len(inputs),len(graph))
print("external",Counter(v for vs in inputs.values() for v in vs).most_common(20))
needed={}
for m in order:
    needed[m]=inputs.get(m,set()).union(*(needed[d] for d in graph[m]))
print("mathlib",sum("Mathlib" in ds for ds in needed.values()),len(set.union(*needed.values())))
print("routes",Counter(tuple(sorted(ds)) for ds in needed.values()).most_common(1)[0][1])

with Path(sys.argv[5]).open("x") as w:
    for m in sorted(inputs):print(m,*sorted(inputs[m]),file=w)
