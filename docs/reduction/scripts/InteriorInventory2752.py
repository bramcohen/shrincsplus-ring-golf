import re,ast,collections,hashlib
from pathlib import Path
src=Path('src')
bands=(src/'Uniform2752InteriorBands.lean').read_text()
plan=(src/'Uniform2752InteriorBandPlan.lean').read_text()
menus={int(i):ast.literal_eval(s) for i,s in re.findall(r'\| (\d) => (\[.*?\])',bands)}
assert set(menus)==set(range(6))
rows=re.findall(r'\| (\d), (\d+) => \((0x[0-9a-f]+), (0x[0-9a-f]+)\)',plan)
assert len(rows)==75 and {(int(k),int(q)) for k,q,*_ in rows}=={(k,q) for k in range(3) for q in range(4,29)}
groups=collections.defaultdict(set)
hits=0
for K,Q,a,b in rows:
 k,q=int(K),int(Q)
 for triple,n in enumerate((a,b)):
  for j in range(5-k if triple else 1,28):
   d=(int(n,16)//6**j)%6
   caps={v for v in menus[d] if v<q}|{q}
   prev={e:max([v for v in caps if v<e]+[0]) for e in caps}
   for m in range(1,q+1):
    assert len([e for e in caps if prev[e]<m<=e])==1
    hits+=1
   for e in caps:
    groups[k,q,e,prev[e]].add((triple,e,j))
assert (len(groups),sum(map(len,groups.values())))==(631,9704)
print(len(groups),sum(map(len,groups.values())),min(map(len,groups.values())),max(map(len,groups.values())),hits)
print(hashlib.sha256(''.join(f'{k} {q} {e} {p} {t} {j}\n' for (k,q,e,p),s in sorted(groups.items()) for t,_,j in sorted(s)).encode()).hexdigest())
