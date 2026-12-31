"""Find previously unpriced successful CPU samples in archived logs on the WB360 graph."""
import sys, runpy, hashlib, re
from pathlib import Path
from collections import Counter
scripts=Path(sys.argv.pop(5))
for stem,h in [("WholeTime","6c98522a691fe1089cf1023c3779e1ff26176ed2da4de5b2f4b45ba756bcc186"),("WholeBundles","fedf7cc0f3b13a5b7d950002848773367eeea685ee454b040849672c0eaf55c2")]:
    assert hashlib.sha256((scripts/(stem+"2752.py")).read_bytes()).hexdigest()==h
wt=runpy.run_path(str(scripts/"WholeTime2752.py"))
live,cost,index,ctx,fixed,added=[wt[k] for k in "live cost index ctx fixed added".split()]
old=index('cae8a714ff')
sources={m:(old if m in fixed else ctx['obj']).get(m) for m in live-cost.keys()}
assert len(sources)==8938
builds=Path(sys.argv[3])
print("known hashes",sum(bool(h) for h in sources.values()),flush=True)
observed={}
jobs=0
hits=Counter()
for job in sorted(builds.iterdir()):
    key=job.name.removeprefix("P-")
    if not re.match(r"\d{8}T\d{6}-",key) or key[:15]>="20261231T040000":continue
    if not (builds.parent/'done'/(job.name+'.json')).exists():continue
    jobs+=1
    for name in job.iterdir():
        if not name.name.endswith(".log"):continue
        m=name.stem
        if not sources.get(m):continue
        hits["logs"]+=1
        src=name.with_suffix(".lean")
        if not src.is_file() or not name.with_suffix(".olean").is_file():continue
        hits["src"]+=1
        text=src.read_bytes()
        if hashlib.sha1(f"blob {len(text)}\0".encode()+text).hexdigest()!=sources[m]:continue
        data=name.read_bytes()
        values=re.findall(rb"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",data)
        if not values or b"error:" in data or b"error(" in data:continue
        u,s=(sum(round(float(t[i])*100) for t in values) for i in [1,2])
        observed[m]=min(observed.get(m,(10**12,)),(u+s,u,s,job.name))
print(jobs,hits,len(observed))
report="".join(m+" "+" ".join(map(str,observed[m]))+"\n" for m in sorted(observed))
print(hashlib.sha256(report.encode()).hexdigest())
if len(sys.argv)>5:
    with Path(sys.argv[5]).open('x') as out:out.write(report)
assert hashlib.sha256(report.encode()).hexdigest()=="ac40d6d37b37f20a758e5148e94974fa4bb27367a3178a130d062818e3ee4b4d"
def residual(x):
    u,s=x
    return max(u-300,0)+max(s-640,0)
pairs={m:(u,s) for m,(_,u,s,j) in observed.items()}
meas={m:cost[m] for m in live&cost.keys()}
def summarize(label,X):
    vals=[pairs[m] for m in X]
    print(label,len(X),sum(u for u,s in vals)/100,sum(s for u,s in vals)/100,sum(map(residual,vals))/100)
for label,x in [('new',pairs.keys()),('bridges',added),('four',ctx['sign'].keys()-added),('R',ctx['R']),('S',fixed.keys())]:
    summarize(label,pairs.keys()&x)
print("largest",sorted(((residual(v),m) for m,v in pairs.items()),reverse=True)[:6])
meas.update(pairs)
n=len(meas)
z=sum(map(residual,meas.values()))/100
print("sample",n,z,z/n)
for bill in [11855.648044,12958.7553]:
    fixed_bill=30452.08+9023+bill+332.46716+360*9.4
    for r in [.58,z/n]:
        total=fixed_bill+z+r*(len(live)-n)
        print(bill,r,total,total/72000,total-.9609*72000,(.9609*72000-fixed_bill-z)/(len(live)-n))
parts=[added,ctx['sign'].keys()-added,ctx['R'],fixed.keys()]
priced=0
for subset in parts:
    X=live&subset
    nobs=len(X&meas.keys())
    u=sum(residual(meas[m]) for m in X&meas.keys())/100
    print("group",len(X),nobs,u,u/nobs,u*len(X)/nobs)
    priced+=u*len(X)/nobs
print("split",priced,priced+55047.195204,priced+56150.30246)
