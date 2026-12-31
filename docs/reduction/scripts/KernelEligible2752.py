"""Reproduce the preflight eligibility and peak screen for the 13 pairs."""
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import csv
import hashlib
import re
import runpy
import sys

route, archive, fresh, out = map(Path, sys.argv[1:])
for path, expected in (
    (route, "c079de3be9c5a5e8bb6f9803c61690725ff1c808a5caff20adc7c50412bf1d21"),
    (archive, "cc0c20e5fdae73595ddc89c85da92c42a5b230c02f81406ed90cccfecc01b742"),
    (fresh, "5e66b30242157e7c40e83d8afa53fd2bf7f2baa223c168e6cbb57022b7b68878"),
):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=expected:
        raise ValueError(path.name)
plan = runpy.run_path(str(Path(__file__).with_name("KernelBundles2752.py")))
rows = {r["module"]:r for r in csv.DictReader(route.open(),delimiter=" ")}
times = defaultdict(list)
for line in archive.open():
    m,job,h,g,status,u,s,rss,n=line.split()
    if status=="ok" and n=="1" and m in rows and rows[m]["sha256"]==g:
        times[m].append((int(rss),int(u)+int(s)))
for r in csv.DictReader(fresh.open(),delimiter="\t"):
    m=r["module"]
    if m in rows and r["status"]=="timed" and rows[m]["sha256"]==r["sha256"]:
        times[m].append((int(r["maxRSSbytes"]),round(float(r["cpu"])*100)))

@cache
def complete(m):
    try:
        return all(complete(d) for d in plan["deps"](m))
    except FileNotFoundError:
        return False

omit = re.compile(r"(?m)^\s*(?:private |protected )?(?:unsafe|macro|elab|syntax|initialize|axiom|module|public import|attribute|scoped|run_cmd)\b|\b(?:implemented_by|sorry|admit|native_decide|bv_decide|shrincs_block)\b|debug.skipKernelTC|set_option profiler")
eligible = {}
counts = Counter()
with out.open("x") as dest:
    for m,r in rows.items():
        c=r["class"]
        src=Path("src",m+".lean")
        if not src.exists() or hashlib.sha256(src.read_bytes()).hexdigest()!=r["sha256"]:continue
        counts[c,"main"]+=1
        if not times[m]:continue
        counts[c,"observed"]+=1
        rss=max(x for x,y in times[m])
        cpu=max(y for x,y in times[m])
        if rss>7100000000 or cpu>40000:continue
        code=src.read_text()
        if omit.search(code) or not complete(m):continue
        counts[c,"eligible"]+=1
        eligible[m]=rss
        ds=re.findall(r"(?m)^import +(\S+)",code)
        print(c,m,r["bytes"],rss,cpu,r["evals"],r["tactics"],code.count("#print axioms"),*ds,file=dest)
print(sorted(counts.items()))
for line in plan["plan"].splitlines():
    tag,*ms=line.split()
    if not all(m in eligible and rows[m]["class"][0]==tag[0] for m in ms):
        raise ValueError(tag)
    print(tag,len(ms),sum(int(rows[m]["bytes"]) for m in ms),max(eligible[m] for m in ms))
print(hashlib.sha256(out.read_bytes()).hexdigest())
