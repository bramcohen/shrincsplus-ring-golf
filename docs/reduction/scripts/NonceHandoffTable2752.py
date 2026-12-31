"""Recreate the Untimed input and source directory from the frozen graph and timing inputs."""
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

ad={m:(int(u),int(s)) for m,_,u,s,_ in map(str.split,open(sys.argv[5]))}
src={m:h for m,h in ctx["obj"].items() if m not in fixed}|{m:h for m,h in old.items() if m in fixed}
lines=[]
for i,ms in enumerate([added,wt["sign"].keys()-added,wt["R"],fixed.keys()]):
    for m in sorted(ms&live):
        fields=[m,src.get(m,"-"),i,*cost.get(m,(-1,-1)),*ad.get(m,(-1,-1)),ctx["sizes"][m],len(ctx["graph"][m])]
        lines.append("\t".join(map(str,fields))+"\n")
data="".join(lines).encode()
print(len(lines),hashlib.sha256(data).hexdigest())
assert hashlib.sha256(data).hexdigest()=="b8a37f157f9df907c5660211821758c893f2d479fc01839a8998115afd3594da"
import subprocess
out=Path(sys.argv[6])
out.mkdir()
(out/"uexact").write_bytes(data)
(out/"utree").write_bytes(subprocess.check_output(["git","ls-tree","-r","7804c3cce7","src/"]))
(out/"ub").mkdir()
with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    for h in sorted({r.split()[1] for r in lines}-{"-"}):
        proc.stdin.write((h+"\n").encode())
        proc.stdin.flush()
        _,kind,n=proc.stdout.readline().split()
        assert kind==b"blob"
        raw=proc.stdout.read(int(n))
        assert proc.stdout.read(1)==b"\n"
        (out/"ub"/h).write_bytes(raw)
    proc.stdin.close()
