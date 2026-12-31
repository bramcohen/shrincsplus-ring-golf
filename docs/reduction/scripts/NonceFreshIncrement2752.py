"""Report new same-source timings beyond the W22.I16 snapshot."""
from pathlib import Path
from decimal import Decimal
import csv,sys,hashlib
source=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(source).hexdigest()=="a5b1bbf584f6d150f87d741a179bb90d377ead4d8f0e2c18add7e7c379c96802"
targets={r["module"]:r["targetSHA256"] for r in csv.DictReader(source.decode().splitlines(),delimiter="\t")
         if r["cohort"]=="unknown" and r["evidence"]!="exact"}
assert len(targets)==7923
best={}
with open(sys.argv[2]) as f:
    for r in csv.DictReader(f,delimiter="\t"):
        m=r["module"]
        if r["status"]!="timed" or r["state"]!="build" or r["sha256"]!=targets.get(m):continue
        c,u,s=[int(Decimal(r[k])*100) for k in ("cpu","user","sys")]
        assert c==u+s
        v=(c,u,s,r["job"],int(r["maxRSSbytes"]))
        best[m]=min(best.get(m,v),v)
with open(sys.argv[3],"x") as w:
    for m,(c,u,s,j,rss) in sorted(best.items()):print(m,c,u,s,rss,file=w)
print("increment",len(best),"remaining",len(targets)-len(best),"clipped s",sum(max(0,u-300)+max(0,s-640) for c,u,s,j,rss in best.values())/100)
print(hashlib.sha256(Path(sys.argv[3]).read_bytes()).hexdigest())
