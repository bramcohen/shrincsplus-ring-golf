"""Check the paired input bodies and collect all measured bundle axiom reports."""
import hashlib,sys,re,subprocess
from collections import Counter
from pathlib import Path
base=Path(sys.argv[1])
orig="e6ad88d472fca62d7e73fd7456cfba3821a1605c"
merged="4fd523b6f86c7a495f31254fd762e377de77f5c6"
def get(rev,f):return subprocess.check_output(["git","show",rev+":"+f])
spec=get(merged,"docs/reduction/scripts/WholePilot2752.py").decode()
names=spec.split("'B003': '''")[1].split("'''")[0].split()
assert len(names)==17
imports={}
bodies=[]
for m in names:
    raw=get(orig,"src/"+m+".lean")
    assert raw==get(orig+"^","src/"+m+".lean")+b"-- probe orig003 1231\n"
    data=raw.removesuffix(b"-- probe orig003 1231\n")
    pattern=rb"(?m)^import ([^\s]+)[ \t]*\n"
    for d in re.findall(pattern,data):
        if d.decode() not in names:imports[d]=None
    bodies.append(b"section\n"+re.sub(pattern,b"",data).rstrip(b"\n")+b"\nend\n")
candidate=b"".join(b"import "+d+b"\n" for d in imports)+b"".join(bodies)
assert candidate==get(merged,"src/WholePilotB003.lean")
with open(sys.argv[2],"x") as out:
    for k,n in [("B003",21),("B032",60),("B009",66)]:
        m="WholePilot"+k
        job=base/("P-20261231T042812-primary-pilot"+k)
        src=get(merged,"src/"+m+".lean")
        assert src==(job/(m+".lean")).read_bytes()
        text=(job/(m+".log")).read_text()
        rows=re.findall(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text)
        assert len(rows)==n
        counts=Counter()
        for name,raw in rows:
            used=tuple(sorted(s.strip() for s in raw.split(",") if s.strip()))
            assert set(used)<={"propext","Classical.choice","Quot.sound"}
            counts[used]+=1
            print(m,name,",".join(used) or "-",sep="\t",file=out)
        print(k,counts)
print(hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
