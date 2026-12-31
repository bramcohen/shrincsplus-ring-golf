"""Measure the shared mask interface against the RoleComparison snapshot."""
from pathlib import Path
from hashlib import sha256
import sys,json
d=Path(sys.argv[1])
rows=[r for r in map(str.split,Path(sys.argv[2]).read_text().splitlines())
      if r[0]=='plan' and r[3].isdigit()]
cost={r[1]:int(r[3]) for r in rows}
role={r[1]:r[4] for r in rows}
data=(d/'ourcounts').read_bytes()
assert sha256(data).hexdigest()=='0a729e6d64ee1b0942611f146b847e65c2bf5b1ce7ec73651c0fb12dce46b19d'
g={m:set(im) for m,ns,im,*_ in map(json.loads,data.splitlines()) if m in cost}
roots=g.keys()-set.union(*g.values())
def reach():
    stack=list(roots)
    hit=set()
    while stack:
        m=stack.pop()
        if m in g and m not in hit:
            hit.add(m)
            stack.extend(g[m])
    return hit
assert reach()==set(g)
top='Uniform2752FinalPTops2752'
clients=['ReaderMeasureMask2752','Uniform2752MaskFirstFacts','Uniform2752MaskRecord']
assert sorted(n for n,i in g.items() if top in i)==clients
assert g[top]=={'Uniform2752FinalPTopsAvg','Uniform2752MaskOwnerWitness'}
g[top]={'Uniform2752MaskAverage','Uniform2752MaskOwnerWitness'}
drop=g.keys()-reach()
print(len(g),len(roots),len(drop),sum(cost[m] for m in drop),cost[top])
for kind in sorted(set(role[m] for m in drop)):
    print(kind,sum(cost[m] for m in drop if role[m]==kind))
print(sha256(('\n'.join(sorted(drop))+'\n').encode()).hexdigest())
