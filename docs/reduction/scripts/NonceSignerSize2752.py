import csv,sys,re,hashlib
from pathlib import Path
from statistics import median,quantiles
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="860a2a943cc221d348ff794dfcb29ad191b847958120fc4cc40a6fc0d07844d0"
rows=list(csv.DictReader(raw.decode().splitlines(),delimiter="\t"))
sizes={a["file"][:-5]:int(a["indent"]) for a in csv.DictReader(open(sys.argv[2]),delimiter="\t")}
records=[]
for a in rows:
    m=a["module"]
    s=(Path(sys.argv[3])/(m+".lean")).read_bytes()
    assert sizes[m]==len(s)
    decl=len(re.findall(rb'(?m)^(?:@\[[^\n]+?\] +)?(?:(?:private|noncomputable|protected|scoped|local|unsafe) +)*(?:def|theorem|lemma|instance|structure|inductive|abbrev|class)\b',s))
    if decl!=sum(int(a[k]) for k in ("proofs","defs","other")):print("diff",m,decl,a["proofs"],a["defs"],a["other"])
    records.append((a["class"],m,int(a["bytes"]),len(s),decl,int(a["clippedCs"])/100))
def rates(rs):
    n=sum(a[4] for a in rs)
    med=median(a[4] for a in rs)
    cost=sum(a[5] for a in rs)
    launch=9.4/(16*med)
    b=sum(a[3] for a in rs)
    def spread(v):return "/".join(f"{x:.3f}" for x in quantiles(v,n=4,method="inclusive"))
    print(len(rs),n,med,b,round(b/n,2),*[round(x,5) for x in (cost/n,launch,cost/n+launch,cost*1000/b,(cost+launch*n)*1000/b)],spread([a[5]/a[4] for a in rs]),spread([a[3]/a[4] for a in rs]))
for c in ["all","paths","numeric","sums","replay","assembly","signer"]:
    print(c,end=" ")
    rates([a for a in records if c=="all" or c==a[0] or (c=="signer" and a[1].startswith("SignLog"))])
with open(sys.argv[4],"x") as w:
    print("class module rawBytes minBytes decl clippedSeconds",file=w)
    for r in records:print(*r,file=w)
print(hashlib.sha256(Path(sys.argv[4]).read_bytes()).hexdigest())
