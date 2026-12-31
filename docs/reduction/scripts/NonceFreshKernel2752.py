"""Audit paired profiler jobs from archived queue output. Never invokes Lean."""
from collections import Counter
from decimal import Decimal as D
from pathlib import Path
import csv
import hashlib
import json
import re
import subprocess
import sys

base, table = map(Path, sys.argv[1:])
full = "476ba3f8dbcbc04c7524d234b3771dd2a982f54b"
probe = "4b076c6c5501c4bf0e8d46a11bdd672ed4c30480"
original = "4fd523b6f86c7a495f31254fd762e377de77f5c6"
rows = list(csv.DictReader(table.open(), delimiter="\t"))

def source(ref, name):
    return subprocess.check_output(["git", "show", ref+":src/"+name+".lean"])

def axioms(log, count):
    lines = re.findall(r"'[^'\n]+' (?:does not depend on any axioms|depends on axioms: \[[^\]]*\])", log)
    if len(lines) != count:
        raise ValueError(("axiom report count", len(lines), count))
    for line in lines:
        if "depends on axioms:" in line:
            used = {s.strip() for s in line.split("depends on axioms: [")[1][:-1].split(",")}
            if not used <= {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(line)
    return lines

def read(ref, name, count, payload):
    digest = hashlib.sha256(payload).hexdigest()
    found = []
    for row in rows:
        if (row["module"], row["role"], row["sha256"]) != (name, "target", digest):
            continue
        job = row["job"]
        meta = base.parent/"done"/(job+".json")
        if not meta.is_file():
            continue
        record = json.loads(meta.read_bytes())
        if record["sha"] != ref or record["probe"] != [name]:
            continue
        if record["result"] != "PASS" or row["state"] != "build" or row["status"] != "timed":
            print(job, "excluded", record["result"], row["status"])
            continue
        if (base/job/(name+".lean")).read_bytes() != payload:
            raise ValueError(job)
        lines = axioms((base/job/(name+".log")).read_text(), count)
        cpu = D(row["user"])+D(row["sys"])
        if cpu != D(row["cpu"]):
            raise ValueError(job)
        print(job, "user sys CPU real RSS", row["user"], row["sys"], cpu, row["real"], row["maxRSSbytes"], "reports", len(lines))
        dependencies = frozenset((r["module"],r["trace"],r["sha256"]) for r in rows
                                 if r["job"]==job and r["status"]=="cached")
        found.append((cpu, lines, dependencies))
    if len(found) > 1:
        raise ValueError(("multiple successful runs", ref, name))
    return found[0] if found else None

def compare(a, b):
    print("same axiom lines", Counter(a)==Counter(b), "same order", a==b)
    if Counter(a) != Counter(b):
        print("removed", Counter(a)-Counter(b), "added", Counter(b)-Counter(a))

def report(k, a, b):
    print(k, "full minus probe CPU", a-b, "share", f"{(a-b)/a:.3%}", "difference from 30% in seconds", a-b-a*D("0.30"))

pairs = []
unprofiled = []
for k, n in (("B003", 21), ("B032", 60), ("B009", 66)):
    m = "WholePilot"+k
    old, a, b = [source(ref, m) for ref in (original, full, probe)]
    flags = b"set_option profiler true\nset_option profiler.threshold 100\n"
    added = ("-- measurement only, never merge: w22-ktc-"+k+"-476ba3f8db-1231\nset_option debug.skipKernelTC true\n").encode()
    if a.count(flags)!=1 or a.replace(flags,b"")!=old or a.replace(flags,added+flags)!=b:
        raise ValueError(m)
    ref = read(original, m, n, old)
    x = read(full, m, n, a)
    y = read(probe, m, n, b)
    if ref and x and y:
        if not (ref[2]==x[2]==y[2]) or len(x[2])!={"B003":19,"B032":857,"B009":9}[k]:
            raise ValueError("dependency mismatch "+k)
        print(k, "identical cached dependencies", len(x[2]))
    if x and y:
        compare(x[1], y[1])
        report(k+" profB matched", x[0], y[0])
        pairs.append((x[0], y[0]))
    else:
        print(k, "missing", "full" if not x else "", "probe" if not y else "")
    if ref and y:
        report(k+" pilotB mixed profiler settings", ref[0], y[0])
        compare(ref[1], y[1])
        unprofiled.append((ref[0], y[0]))
    if ref and x:
        print(k, "profiler minus original CPU", x[0]-ref[0])
        compare(ref[1], x[1])
if len(pairs)==3:
    report("pooled profB matched", *map(sum, zip(*pairs)))
if len(unprofiled)==3:
    report("pooled pilotB mixed profiler settings", *map(sum, zip(*unprofiled)))
