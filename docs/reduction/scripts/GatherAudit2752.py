"""Check the six packet modules and six index callers from archived logs."""
from collections import Counter
from pathlib import Path
import csv, hashlib, json, re, runpy, subprocess, sys

pair = runpy.run_path(str(Path(__file__).with_name("NonceKernelPairs2752.py")))
base = "e5218de4e6e82e71d16cc62501eff15100042dc3"
candidate = "4c7caa031aa416d1135385e2d47e5e09fc25f105"
positive = "660cf97be7da07e098a90fab57deed94bcec6a6a"
prefix = "Alias29ContactsPairGather"
quads = [prefix+"Quad"+str(i)+"0" for i in range(6)]
row3 = [prefix+"Quad3"+str(i) for i in range(1,7)]
indices = [prefix+"Index"+str(i) for i in range(6)]

def source(rev, m):
    return subprocess.check_output(["git", "show", rev+":src/"+m+".lean"])

def audit(folder, rev, m):
    times, _, lines = pair["read"](folder, m, source(rev, m))
    expected = re.findall(r"(?m)^#print axioms +(\S+)", source(rev, m).decode())
    if Counter(name for name, _ in lines) != Counter("Alias29.PairLite."+q for q in expected):
        raise ValueError("wrong axiom names")
    print(m, "CPU real RSS", times[2]/100, times[3]/100, times[4])
    for name, used in lines:
        print(m, name, used or "none")
    return times

def main(root):
    for m in quads+indices+row3:
        src = source(positive, m)
        if m not in row3 and src!=source(candidate, m):
            raise ValueError(m)
        restored = src.replace(b"import GatherCache2752", b"import ShrinkGather2752")
        restored = restored.replace(b"eval% gatherCached ", b"eval% gatherData ")
        if restored != source(base, m) or src.count(b"#print axioms ") != (7-int(m[-1]) if m not in indices else 1):
            raise ValueError(m)
    old = root/"P-20261231T065249-primary-portalias1"
    controls = {m:audit(old, base, m) for m in (quads[0],row3[-1])}
    traces = {}
    for folder, rev in [(old, base), (root/"P-20261231T072222-primary-portint2",
                                      "f480d41e26707500e8d8d0ca9d27c11e183e5109")]:
        with (folder/"MANIFEST.tsv").open() as f:
            rows = {r["module"]:r for r in csv.DictReader(f, delimiter="\t")}
        for m in quads+row3+[prefix, prefix+"Cell", "ShrinkGather2752"]:
            raw = source(rev, m)
            sig = (rows[m]["sha256"], rows[m]["trace"])
            if sig[0]!=hashlib.sha256(raw).hexdigest() or traces.setdefault(m,sig)!=sig:
                raise ValueError(("source or trace mismatch", m))
            if m not in quads[1:4] and not (m in row3[:-1] and folder==old):
                continue
            if rows[m]["state"]!="build" or (folder/(m+".lean")).read_bytes()!=raw:
                raise ValueError(m)
            if not re.search(r"(?m)^"+m+r" rc 124 ", (folder/"build.out").read_text()):
                raise ValueError("missing timeout")
            log = (folder/(m+".log")).read_text()
            if (folder/(m+".olean")).exists() or "axioms" in log:
                raise ValueError(("inspect partial output", m))
            t = pair["parse"](log, keep_failure=True)
            print(folder.name, m, "censored CPU real RSS", t[2]/100, t[3]/100, t[4])
    count = 0
    for job, rev, targets in [
        ("20261231T100020-primary-gathercache1", candidate, quads[1:2]),
        ("20261231T100020-primary-gathercache2", candidate, quads[:1]+quads[2:]+indices),
        ("20261231T113703-astra-w22-gatherpositive3", positive, row3+[indices[3]]),
    ]:
        meta = root.parent/"done"/(job+".json")
        if not meta.exists():
            print(job, "no result")
            continue
        d = json.loads(meta.read_bytes())
        if d["sha"]!=rev or sorted(d["probe"])!=sorted(targets):
            raise ValueError(job)
        if d.get("result")!="PASS":
            print(job, "excluded", d.get("result","no result"))
            continue
        for m in targets:
            t = audit(root/job, rev, m)
            if m in controls:
                print(m, "CPU saved", (controls[m][2]-t[2])/100)
            count += 1
    print("validated target processes", count, "of 19")

if __name__=="__main__":
    main(Path(sys.argv[1]))
