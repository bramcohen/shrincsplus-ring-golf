"""List exact command replacement coverage and individual axiom reports from one job."""
from collections import Counter
from pathlib import Path
import csv, hashlib, json, re, subprocess, sys

root = Path(sys.argv[1])
job = sys.argv[2]
d = root/job
rev = json.loads((root.parent/"done"/(job+".json")).read_bytes())["sha"]
original = "c9a4bd4c9f04c34d41069d42cc54dbc0d9218b7b"
paths = subprocess.check_output(["git","diff","--diff-filter=M","--name-only",
                                 original+"^",original,"--","src"],text=True).splitlines()
with (d/"MANIFEST.tsv").open() as f:
    manifest = {r["module"]:r for r in csv.DictReader(f,delimiter="\t")}
errors = set(re.findall(r"(?m)^(\S+) rc -?[1-9]\d* ",(d/"build.out").read_text()))
state, reports, witnesses = Counter(), Counter(), Counter()
permitted = {"propext","Classical.choice","Quot.sound"}
proc = subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
for path in paths:
    m = Path(path).stem
    proc.stdin.write((rev+":"+path+"\n").encode())
    proc.stdin.flush()
    _,kind,size = proc.stdout.readline().split()
    data = proc.stdout.read(int(size))
    if kind!=b"blob" or proc.stdout.read(1)!=b"\n":
        raise ValueError(m)
    names = re.findall(r"(?m)^abbrev (\S+)\.res : \S*Result := eval%",data.decode())
    if not names:
        continue
    log = d/(m+".log")
    if m not in manifest:
        status = "out"
    elif manifest[m]["sha256"]!=hashlib.sha256(data).hexdigest():
        status = "changed"
    elif manifest[m]["state"]!="build":
        status = "cached"
    elif not log.exists():
        status = "notrun"
    elif m in errors or not (d/(m+".olean")).is_file():
        status = "failed"
    else:
        status = "ok"
    state[status,"modules"] += 1
    state[status,"witnesses"] += len(names)
    if status!="ok":
        continue
    if (d/(m+".lean")).read_bytes()!=data:
        raise ValueError(m)
    text = log.read_text()
    ls = re.findall(r"(?m)^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text)
    for n,r in ls:
        reports[r] += 1
        if r and not set(r.split(", "))<=permitted:
            raise ValueError((m,n,r))
    for name in names:
        matches = {(n,r) for n,r in ls if n==name or n.endswith("."+name)}
        if len(matches)!=1:
            raise ValueError((m,name,matches))
        (n,r), = matches
        witnesses[r] += 1
        print("report",m,n,r)
proc.stdin.close()
if proc.wait()!=0 or sum(n for (_,k),n in state.items() if k=="witnesses")!=1169:
    raise ValueError("unexpected command count")
print("coverage",state)
print("reports",reports.most_common(10))
print("witnesses",witnesses)
