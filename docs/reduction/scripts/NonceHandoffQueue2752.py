"""Reconstruct W22 queue handoff rows without private checkout paths."""
from pathlib import Path
from collections import Counter
import subprocess,hashlib,json,sys
from datetime import datetime,timezone
q=Path(sys.argv[1])
cut=datetime(2026,12,31,6,4,tzinfo=timezone.utc).timestamp()
wd={p.stem for p in (q/"withdrawn").glob("*-astra-w22-*") if p.stat().st_mtime<cut}
rows={}
for d in ["done","running","incoming"]:
    for p in sorted((q/d).glob("*-astra-w22-*.json")):
        if p.stem in wd or p.stem[:15]>'20261231T001211':continue
        j=json.loads(p.read_bytes())
        rows[p.stem]=(j["sha"],j["probe"])
def blobs(requests):
    return subprocess.check_output(["git","cat-file","--batch-check=%(objectname)"],input="".join(s+"\n" for s in requests),text=True).splitlines()
keys=[(k,h,m) for k,(h,ms) in sorted(rows.items()) for m in ms]
refs=["90e738c01","f403bea40","16470c1ec","f07aeb3b3","3ad7f2a43","ba77e73e2"]
lookup=[(ref or h)+":src/"+m+".lean" for k,h,m in keys for ref in [""]+refs]
vals=iter(blobs(lookup))
with open(sys.argv[2],"x") as out:
    for k,h,m in keys:
        b=next(vals)
        same=[r for r in refs if next(vals)==b]
        assert len(b)==40
        print(k,h,m,b,",".join(same) or "-",sep="\t",file=out)
print(len(rows),len(keys),len(wd),hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest())
