"""CPU coverage accounting only. Uses frozen text inventories and completed job logs."""
import csv, hashlib, re, subprocess, sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

def frozen(path, digest):
    data = Path(path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    return data.decode().splitlines()

s = frozen(sys.argv[1], "e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce")
rows = {r["name"]:r for r in csv.DictReader(s, delimiter="\t")}
manifest = frozen(sys.argv[2], "a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce")
drop = set(subprocess.check_output(["git", "show", "090ff7f46:docs/reduction/scripts/SignerBypass2752.txt"], text=True).split())
signer = {m:h for role,m,h,_ in map(str.split, manifest) if role!="extra" and m not in drop}
assert len(signer)==2019
builds = Path(sys.argv[3])
p = "Uniform2754"
lc = {m for m in rows if m.startswith(p+"Load")} | {p+x for x in "Certified ReplayForecast TightLedger ReplayLedger FinalPooled FinalExact".split()} | {p+"Final"+x for x in "Joined21 Direct21 Slips21 Calibrated21 Dispatch21 Reviewed21 Forest".split()} | {p+"ReplayVerified"+str(i) for i in (15,16,19,20,21)}
assert len(lc)==124 and lc <= rows.keys()
def source(sha):
    return {name[:-5]:meta.split()[2] for line in subprocess.check_output(["git","ls-tree",sha+":src"], text=True).splitlines() for meta,name in [line.split("\t")] if name.endswith(".lean")}

jobs = {"P-20261229T232229-primary-capsplit2":"9c1dd1ff6",
        "P-20261230T032701-primary-capsplit3":"9c1dd1ff6",
        "P-20261230T150400-primary-a5lower2":"2d983209f"}
times = {}
for job,ref in jobs.items():
    blobs = source(ref)
    for log in (builds/job).glob("*.log"):
        m=log.stem
        if m not in signer or signer[m]!=blobs.get(m) or not log.with_suffix(".olean").exists():
            continue
        data=log.read_bytes()
        cost=re.findall(rb"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",data)
        if b"error:" in data or b"error(" in data or not cost:
            continue
        u,k=(sum(float(t[i]) for t in cost) for i in [1,2])
        times[m]=min(times.get(m,(float("inf"),)), (round(u+k,2),u,k))

print("matched signer",len(times),tuple(round(sum(x[i] for x in times.values()),2) for i in range(3)))
print("overlaps", Counter(rows[m]["group"] for m in signer if m in rows))
print("lc",len(lc))

def group(m):
    for pat,g in [("Reader|Coupled","G3.5"),("Keygen","G8.2"),("Verif","G8.3"),("Image","G8.1"),("Sign","G7.3"),("Interior","G5.3"),("LateSum|WalkGuardGrid","G6.3"),("Quiet|FinalPGuard","G9.2"),("RimArithmetic","G9.3"),("Chain","G9.4"),("Paired|Ordinary","G9.5"),("FinalP|Columns","G9.6"),("Transport|Outside","G9.7")]:
        if re.search(pat,m):
            return g
    return "G9.8"

groups=defaultdict(dict)
for m,r in rows.items():
    g=r["group"]
    if m in lc or m in signer or m in drop:
        continue
    key=group(m) if g=="S" else "R"+g[:3]
    groups[key][m]=None if r["cpu"]=="-" else tuple(float(r[k]) for k in ["cpu","user","sys"])
groups["four"]={m:times.get(m) for m in signer}
def stats(v):
    pos=[x for x in v if x is not None]
    return (len(v),len(pos),*(round(sum(x[i] for x in pos),2) for i in range(3)),round(sum(max(x[0]-5.76,0) for x in pos),2),round(sum(max(x[0]-5.76,0) for x in pos)+4.46*(len(v)-len(pos)),2))
for k,d in sorted(groups.items()):print(k,*stats(d.values()))
allv=[x for g in groups.values() for x in g.values()]
print("total",stats(allv))
print("drop",Counter(rows[m]["group"] for m in drop if m in rows))

from math import ceil
products = frozen(sys.argv[4],"cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8")
old = Counter()
prod = Counter()
for r in csv.DictReader(products,delimiter="\t"):
    if r["retained"]!="1":
        continue
    m=r["module"]
    if re.search(r"Cell\d",m):
        continue
    k="Scalar" if "Scalar" in m else ("FullLow" if "FullLow" in m else "banks")
    prod[k]+=float(r["cpu"])
    old[k]+=float(r["sys"])
print("measured PB shared",prod,old)
assert abs(sum(prod.values())-8930.18)<0.01
step=55749.16*33/32
prod.update({"contracts":step*132028/844460,
             "offers":step/4*121539/376365,
             "weighted":step*.375*1885129/4572309,
             "StepG":.2*17238.08*33/32,
             "otherCell":1914.59+(1914.59-9.55)/32,
             "adapters":3000})
print("PB",sum(prod.values()),"Fuse at equal rates",step*.375*206530/4572309)
costs=dict(prod)
fixed={"G2":11623, "G4":2694.082932,"G5":3877.46515,"G6.1":6000,"G6.2":6083.53,"G8batch":332.46716}
costs.update(fixed)
# Charge only one price per family. Report possible overlaps separately.
costs.update({k:stats(d.values())[-1] for k,d in groups.items()})
sct=sum(len(g) for k,g in groups.items() if k.startswith("G"))
rct=sum(len(g) for k,g in groups.items() if k.startswith("R"))
print(sct,rct)
bundles=ceil(sct/12)+ceil(rct/12)+117
costs["launch"]=bundles*5.76
assert bundles==783
assert stats(allv)==(10004,1573,17074.76,7060.72,10014.04,8050.45,45652.71)
print("ranked",[(k,round(v,2)) for k,v in sorted(costs.items(),key=lambda p:-p[1])])
meas=[x for x in allv if x]
print("system residual",round(sum(max(x[2]-5.76,0) for x in meas),2),
      round(sum(min(x[2],max(x[0]-5.76,0)) for x in meas),2))
for name,P in [("PB",ceil(sum(prod.values()))),("PC",30452.08)]:
    for price in (0,4.46):
        core = P + sum(fixed.values()) + 8050.45 + costs["launch"] + price*(len(allv)-len(meas))
        print(name,price,core,core/2-36000,"with 60 lanes",core+8127.552-6083.53)
print("launch",bundles,costs["launch"],"credited",sum(min(5.76,x[0]) for x in meas))

# Alternative sensitivity substitutes census prices at family level.
targets={"G9.2":600,"G9.3":5763.87,"G9.4":900,"G9.5":900,"G9.6":500,"G9.7":750,"G9.8":1312,
         "G3.5":470,"R3.1":490,"R3.2":460,"R3.3":490,"R3.4":490,"G8.1":300,"G8.2":200}
# Treat all remaining signer rows as G7 and combine G8.3.
family = {g:v for g,v in costs.items() if g not in groups and g!="G8batch"}
for k,v in targets.items():
    family[k]=max(v,stats(groups[k].values())[5])
family["G7"]=max(1400,sum(stats(groups[k].values())[5] for k in ["four","R7.1","R7.2","G7.3"]))
family["G8.3"]=max(400,fixed["G8batch"]+stats(groups["G8.3"].values())[5])
family["G1.5?"]=3083.94
print("census",[(k,round(v,2)) for k,v in sorted(family.items(),key=lambda p:-p[1])])
print("census total",sum(family.values()),"gap",sum(family.values())/2-36000)
for cap in (12,16,20,24):
    b=ceil(sct/cap)+ceil(rct/cap)+117
    print("cap",cap,b,"cpu",b*5.76,"ideal delta",(783-b)*2.88)
