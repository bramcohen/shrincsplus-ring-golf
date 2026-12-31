"""Check all ReaderPassing objects in follow15 against original queue processes."""
from collections import Counter
from pathlib import Path
import csv, hashlib, re, runpy, subprocess, sys

rev = "234c1c7cde4f9bf8237f389fbfb0559e75b29025"
parse = runpy.run_path(str(Path(__file__).with_name("NoncePairMeasurement2752.py")))["parse"]


def records(d):
    with (d/"MANIFEST.tsv").open() as f:
        return {r["module"]: r for r in csv.DictReader(f,delimiter="\t")
                if r["module"].startswith("ReaderPassing")}


def main(root):
    final, = root.glob("*-primary-a5follow15/MANIFEST.tsv")
    index = records(final.parent)
    if len(index)!=19:
        raise ValueError("wrong module count")
    processes = {}
    for file in sorted(root.glob("*-primary-a5*/MANIFEST.tsv"),reverse=True):
        for m,r in records(file.parent).items():
            if m not in index or r["state"]!="build" or m in processes:
                continue
            if any(r[k]!=index[m][k] for k in ("trace","sha256")):
                continue
            if (file.parent/(m+".olean")).is_file():
                processes[m]=file.parent
    missing = set(index)-set(processes)
    if missing:
        raise ValueError(("no matched objects",sorted(missing)))
    total = Counter()
    for m,row in sorted(index.items()):
        d = processes[m]
        raw = subprocess.check_output(["git","show",rev+":src/"+m+".lean"])
        if not (final.parent/(m+".olean")).is_file() or (d/(m+".lean")).read_bytes()!=raw:
            raise ValueError(("object or source",m))
        if hashlib.sha256(raw).hexdigest()!=row["sha256"]:
            raise ValueError(("digest",m))
        log = (d/(m+".log")).read_text()
        timing = parse(log)
        if not timing:
            raise ValueError(("process",m))
        queries = re.findall(r"(?m)^\s*#print axioms\s+(\S+)",raw.decode())
        ax = re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",log)
        if not queries or len(ax)!=len(queries):
            raise ValueError(("reports",m,len(queries),len(ax)))
        for q,(name,used) in zip(queries,ax):
            deps = {s.strip() for s in used.split(",") if s.strip()}
            if not (name==q or name.endswith("."+q)) or not deps <= {"propext","Classical.choice","Quot.sound"}:
                raise ValueError((m,q,name,used))
            print(m,name,",".join(sorted(deps)) or "none")
            total["reports"]+=1
        print("process",m,d.name,len(raw),timing[2],timing[4])
        total["rawB"]+=len(raw)
        total["CPUcs"]+=timing[2]
        total["peakB"]=max(total["peakB"],timing[4])
    print("checked",len(index),sorted(total.items()))


if __name__=="__main__":
    main(Path(sys.argv[1]))
