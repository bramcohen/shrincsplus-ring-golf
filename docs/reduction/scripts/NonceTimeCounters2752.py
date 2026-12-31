"""Read macOS time -l logs and archive metadata for matched queue records."""
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,re,sys
records=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(records).hexdigest()=="b00ec0388dada517020a444ceda50b4d42dbaec354d688f616c6cea4b92f298f"
prefix=Path(sys.argv[2])
fields=["maximum resident set size","page reclaims","page faults","block input operations","voluntary context switches","involuntary context switches"]
for line in records.decode().splitlines():
    m,c,u,s,j=line.split()
    loc=prefix/j
    log=(loc/(m+".log")).read_text(errors="replace")
    metrics=[sum(map(int,re.findall(r"(?m)^\s*(\d+)\s+"+field+"$",log))) for field in fields]
    tr=loc/(m+".trace")
    trace=tr.read_text().strip() if tr.exists() else "-"
    ilean=loc/(m+".ilean")
    obj=loc/(m+".olean")
    print(m,j,u,s,trace,obj.stat().st_size,ilean.stat().st_size if ilean.is_file() else 0,*metrics)
