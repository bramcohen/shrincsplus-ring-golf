"""Export pilot-batch jobs plus fresh logs from jobs submitted before the cutoff."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import csv,hashlib,json,re,runpy,sys
parse=runpy.run_path(str(Path(__file__).with_name("NoncePairMeasurement2752.py")))["parse"]
base,out=map(Path,sys.argv[1:3])
start=sys.argv[3] if len(sys.argv)>3 else "20261231T042812"
cut=datetime.strptime(start,'%Y%m%dT%H%M%S').replace(tzinfo=timezone.utc).timestamp()
results={}
with out.open("x") as dest:
    print("module","state","user","sys","real","maxRSSbytes","job","status","role","cpu","bytes","sha256","trace","reclaims","faults","batch",sep="\t",file=dest)
    for job in sorted(base.iterdir()):
        key=job.name.removeprefix("P-")
        manifest=job/"MANIFEST.tsv"
        if not re.match(r"\d{8}T\d{6}-",key) or not manifest.is_file():continue
        previous=key[:15]<start
        if previous and not any(p.stat().st_mtime>=cut for p in job.glob("*.log")):continue
        label=key[16:]
        metadata=next((base.parent/d/(job.name+".json") for d in ("done","running","incoming") if (base.parent/d/(job.name+".json")).exists()),None)
        meta=json.loads(metadata.read_bytes()) if metadata else {}
        targets=set(meta.get("probe",[]))
        output=(job/"build.out").read_text(errors="replace") if (job/"build.out").is_file() else ""
        wrappers=set(re.findall(r"probe, imports only, not compiled: (\S+)",output))
        blocked=set(re.findall(r"(?m)^SKIP (\S+)",output))
        failures={m for m,r in re.findall(r"(?m)^(\S+) rc (-?\d+)",output) if int(r)}
        counts=Counter()
        measured={}
        with manifest.open() as f:
            for r in csv.DictReader(f,delimiter="\t"):
                m=r["module"]
                state=r["state"]
                role="target" if m in targets else "wrapper" if m in wrappers else "dependency"
                src=job/(m+".lean")
                log=job/(m+".log")
                if previous and (not log.exists() or log.stat().st_mtime<cut):continue
                n="-"
                v=None
                if state!="build":status="cached"
                elif m in wrappers:status="importsOnly"
                elif m in blocked:status="blocked"
                elif not log.is_file():status="noLog"
                else:
                    data=log.read_text(errors="replace")
                    v=parse(data,keep_failure=True)
                    if m in failures or v is not None and parse(data) is None:status="failed"
                    elif not v or not (job/(m+".olean")).is_file():status="incomplete"
                    elif not src.exists() or hashlib.sha256(src.read_bytes()).hexdigest()!=r["sha256"]:status="sourceUnverified"
                    else:
                        status="timed"
                        measured[m]=v
                    if src.exists():n=src.stat().st_size
                counts[status]+=1
                times=["-"]*4
                cpu=rec=fault="-"
                if v:
                    u,s,c,t,rss,rec,fault=v
                    times=[f"{ncs/100:.2f}" for ncs in (u,s,t)]+[rss]
                    cpu=f"{c/100:.2f}"
                print(m,state,*times,job.name,status,role,cpu,n,r["sha256"],r["trace"],rec,fault,"earlier" if previous else "current",sep="\t",file=dest)
        matched={m:v for m,v in measured.items() if m in targets}
        if previous:
            print(job.name,"earlier",dict(counts))
            continue
        print(job.name,meta.get("result","open"),dict(counts),"targets",len(matched),"/",len(targets))
        if matched:
            sums=[sum(v[i] for v in matched.values())/100 for i in range(4)]
            peak=max(v[4] for v in matched.values())
            print("user sys cpu sumReal maxRSS",*sums,peak)
            if matched.keys()==targets and meta.get("result")=="PASS":
                results[label]=(len(matched),sums,peak)
a=results.get("primary-orig003")
b=results.get("primary-pilotB003")
if a and b and (a[0],b[0])==(17,1):
    print("merged minus original user sys cpu sumReal maxRSS",*[round(y-x,2) for x,y in zip(a[1],b[1])],b[2]-a[2])
print("SHA256",hashlib.sha256(out.read_bytes()).hexdigest())
