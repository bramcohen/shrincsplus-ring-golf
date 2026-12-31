"""Static external import metadata. No Lean processes."""
import json,sys,hashlib
from pathlib import Path
from collections import Counter
p=Path(sys.argv[1])
roots=[Path(x) for x in p.read_text().strip().split(":")]
direct={d for line in Path(sys.argv[2]).read_text().splitlines() for d in line.split()[1:]}
where={}
for root in roots:
    if root.is_dir():
        for entry in root.iterdir():where.setdefault(entry.name.split(".")[0],root)
todo=sorted(direct|{"Init"})
edges={}
sizes={}
miss=set()
while todo:
    m=todo.pop()
    if m in edges:continue
    part=m.split(".")
    if part[0] not in where:
        miss.add(m);edges[m]=set();continue
    stem=where[part[0]].joinpath(*part)
    side=stem.with_suffix(".ilean")
    if not side.exists():
        miss.add(m);edges[m]=set();continue
    data=side.read_bytes()
    marker=b'"directImports":'
    if marker in data:
        start=data.index(marker)+len(marker)
        ds=json.JSONDecoder().raw_decode(data[start:data.index(b',"module":',start)].decode())[0]
    else:ds=json.loads(data)["directImports"]
    edges[m]={r[0] for r in ds}
    todo.extend(edges[m])
    sizes[m]=tuple(f.stat().st_size if f.exists() else 0 for f in (stem.with_suffix('.olean'),stem.with_suffix('.olean.private'),stem.with_suffix('.ir')))
print("external",len(edges),len(sizes),len(miss),sorted(miss)[:10])
with Path(sys.argv[3]).open("x") as w:
    for m in sorted(edges):print(m,*sizes.get(m,(0,0,0)),*sorted(edges[m]),file=w)
