"""Measure class coverage on the frozen route, keeping one observation per process."""
from collections import defaultdict
from decimal import Decimal
from pathlib import Path
import csv, hashlib, statistics, sys

route, archive, fresh = map(Path, sys.argv[1:])
for path in route, archive, fresh:
    print(hashlib.sha256(path.read_bytes()).hexdigest())
rows = {r["module"]:r for r in csv.DictReader(route.open(), delimiter=" ")}
if len(rows)!=16027 or sum(int(r["bytes"]) for r in rows.values())!=112971588:
    raise ValueError("wrong route")
times = defaultdict(dict)

def add(m, job, sha, cpu):
    if m not in rows or sha!=rows[m]["sha256"]:
        return
    if times[m].setdefault(job, cpu)!=cpu:
        raise ValueError((m, job, cpu))

for line in archive.open():
    m, job, manifest, sha, status, u, s, rss, n = line.split()
    if status=="ok" and n=="1" and sha==manifest:
        add(m, job, sha, int(u)+int(s))
for r in csv.DictReader(fresh.open(), delimiter="\t"):
    if r["state"]=="build" and r["status"]=="timed":
        add(r["module"], r["job"], r["sha256"], int(Decimal(r["cpu"])*100))

print("class measured total measuredB totalB minCPU medianCPU maxCPU repeated")
for c in ("Kernel","Tactic","Data","Glue","all"):
    sizes = {m:int(r["bytes"]) for m,r in rows.items() if c=="all" or r["class"]==c}
    names = sorted(sizes.keys() & times.keys())
    series = [times[m].values() for m in names]
    print(c, len(names), len(sizes), sum(sizes[m] for m in names), sum(sizes.values()),
          *(sum(f(v) for v in series)/100 for f in (min,statistics.median,max)),
          sum(len(v)>1 for v in series))
