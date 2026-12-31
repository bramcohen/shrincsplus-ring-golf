import hashlib,sys
from pathlib import Path
from itertools import combinations
from collections import Counter
data=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest()=="db383c2c8cd008a446f7734e3a8c39bc342649a0fb21c891b5350a1e86a88fdf"
full={m for m,*ds in map(str.split,data.decode().splitlines()) if "Mathlib" in ds}
assert len(full)==7
for f in sorted(Path(sys.argv[2]).glob("Frontier.*.tsv")):
    data=f.read_bytes()
    front={}
    for line in data.decode().splitlines():
        k,_,_,_,ps,ms=line.split("\t")
        front[k]=(set(ms.split())&full).union(*(front[p] for p in ps.split()))
    cnt=Counter(frozenset(s) for s in front.values())
    def hits(p):return sum(v for s,v in cnt.items() if s and s<=set(p))
    best=[max((hits(p),p) for p in combinations(sorted(full),n)) for n in range(8)]
    print(len(front),hashlib.sha256(data).hexdigest(),[n for n,_ in best],best[2][1])
    if len(front)==189:
        for s,n in cnt.most_common():print(n," ".join(sorted(s)))
        for n,p in best[1:]:print(n,round(189*(9.4-8.21235)/n,6),p)
