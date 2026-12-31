"""Check the six packet modules and six index callers from archived logs."""
from collections import Counter
from pathlib import Path
import json, re, runpy, subprocess, sys

pair = runpy.run_path(str(Path(__file__).with_name("NonceKernelPairs2752.py")))
base = "e5218de4e6e82e71d16cc62501eff15100042dc3"
candidate = "4c7caa031aa416d1135385e2d47e5e09fc25f105"
prefix = "Alias29ContactsPairGather"
quads = [prefix+"Quad"+str(i)+"0" for i in range(6)]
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
    for m in quads+indices:
        src = source(candidate, m)
        restored = src.replace(b"import GatherCache2752", b"import ShrinkGather2752")
        restored = restored.replace(b"eval% gatherCached ", b"eval% gatherData ")
        if restored != source(base, m) or src.count(b"#print axioms ") != (7 if m in quads else 1):
            raise ValueError(m)
    old = root/"P-20261231T065249-primary-portalias1"
    control = audit(old, base, quads[0])
    for m in quads[1:4]:
        if (old/(m+".lean")).read_bytes()!=source(base, m):
            raise ValueError(m)
        if not re.search(r"(?m)^"+m+r" rc 124 ", (old/"build.out").read_text()):
            raise ValueError("missing timeout")
        t = pair["parse"]((old/(m+".log")).read_text(), keep_failure=True)
        print(m, "censored CPU real RSS", t[2]/100, t[3]/100, t[4])
    count = 0
    for n, targets in [(1,quads[1:2]), (2,quads[:1]+quads[2:]+indices)]:
        job = "20261231T100020-primary-gathercache"+str(n)
        meta = root.parent/"done"/(job+".json")
        if not meta.exists():
            print(job, "no result")
            continue
        d = json.loads(meta.read_bytes())
        if d["sha"]!=candidate or sorted(d["probe"])!=sorted(targets):
            raise ValueError(job)
        if d["result"]!="PASS":
            print(job, "excluded", d["result"])
            continue
        for m in targets:
            t = audit(root/job, candidate, m)
            if m==quads[0]:
                print("Quad00 CPU saved", (control[2]-t[2])/100)
            count += 1
    print("validated candidate targets", count, "of 12")

if __name__=="__main__":
    main(Path(sys.argv[1]))
