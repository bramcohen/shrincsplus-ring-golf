"""Collect archive metadata and process counters, without launching Lean."""
import sys,re,csv,hashlib
from pathlib import Path
from datetime import datetime,timezone
cutoff=datetime(2026,12,31,5,30,tzinfo=timezone.utc).timestamp()
builds=Path(sys.argv[1])
with open(sys.argv[2],"x") as out:
    for job in sorted(builds.iterdir()):
        if not job.is_dir() or job.name.endswith(".scan"):continue
        index=job/"MANIFEST.tsv"
        rows={}
        if index.is_file():
            with index.open() as f:
                rows={r["module"]:r for r in csv.DictReader(f,delimiter="\t") if r.get("state")=="build"}
        logs={p.stem:p for p in job.glob("*.log")}
        for m in sorted(rows.keys()|logs.keys()):
            row=rows.get(m,{})
            file=logs.get(m)
            sha=row.get("sha256","-")
            hit=file is not None and file.stat().st_mtime<=cutoff
            if not hit and (not row or index.stat().st_mtime>cutoff):continue
            data=file.read_bytes() if hit else b""
            values=re.findall(rb"([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys",data)
            u,s=[sum(round(float(t[i])*100) for t in values) for i in (1,2)]
            rss=max(map(int,re.findall(rb"(\d+)\s+maximum resident set size",data)),default=0)
            src=job/(m+".lean")
            copy=hashlib.sha256(src.read_bytes()).hexdigest() if hit and src.is_file() else "-"
            status="ok"
            if not hit:status="noLog"
            elif not values or not rss:status="incomplete"
            elif b"error:" in data or b"error(" in data or b"lean::" in data or b"terminated abnormally" in data:status="error"
            elif not file.with_suffix(".olean").exists():status="noObject"
            elif sha!="-" and copy!="-" and sha!=copy:status="conflict"
            print(m,job.name,sha,copy,status,u,s,rss,len(values),sep="\t",file=out)
