"""Rebase residuals on the WB360 membership, using the TR7 charge model."""
import sys,runpy
from pathlib import Path
from collections import Counter
rank=runpy.run_path(str(Path(__file__).with_name("NonceTimeRank2752.py")))
frozen,groups,drop=(rank[k] for k in ("frozen","groups","drop"))
wb = frozen(sys.argv[5],"2ee62543f95207bcb1afd7a3072aaba83ce05fc2d78730e775d334b31ff0ec24")
names={m for line in wb for m in line.split("\t")[-1].split()}
assert len(names)==12075
d={m:v for group in groups.values() for m,v in group.items()}
assert len(d)==10004
def split(v):
    return max(0,v[1]-3)+max(0,v[2]-6.4)
def show(keep):
    t=sorted([(split(d[m]),m) for m in keep if d[m]],reverse=True)
    allcost=sum(v for v,m in t)
    print(len(keep),len(t),len(keep)-len(t),round(allcost,2),round(allcost*len(keep)/len(t),2),t[:3])
    return t
show(d)
lost=show(d.keys()-names)
left=show(d.keys()&names)
print("other names",len(names-d.keys()),len(names&drop))
print("lost",Counter(k for k,ds in groups.items() for m in ds if m not in names))
for k,ds in sorted(groups.items()):
    kept=names&ds.keys()
    cost=sum(split(d[m]) for m in sorted(kept) if d[m])
    if cost>=70:print(k,len(kept),sum(bool(d[m]) for m in kept),round(cost,2))
def project(parts):
    total=0
    for group in parts:
        t=sorted(split(d[m]) for m in group if d[m])
        if not t:continue
        raw=sum(t)
        print(len(group),len(t),round(raw,2),round(raw/len(t),4),round(raw*len(group)/len(t),2))
        total+=raw*len(group)/len(t)
    return total
u=names&d.keys()
family=[u&groups[k].keys() for k in ['four','G9.4','G9.6','G9.7','G9.8']]
other=u-set.union(*family)
print("strata")
strata=project(family+[other])
print("stratified",strata)
overall=sum(x for x,m in left)/len(left)
hybrid=strata-126.50*3073/182+126.50+2891*overall
for model in [overall*len(u),strata,hybrid]:
    for low in [11855.648044,12958.755300]:
        fixed=30452.08+9023+low+332.46716+360*9.40
        tot=fixed+model
        print("clock",fixed,model,tot,tot/72000,tot-72000*.9609,tot-72000*.95)
