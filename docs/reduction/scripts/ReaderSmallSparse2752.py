"""Check support of SmallBuilt and order-preserving compaction at 315d20a4c."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import runpy
import subprocess

assert __debug__
cases = runpy.run_path(str(Path(__file__).with_name("ReaderSmallArms2752.py")))["cases"]
src = subprocess.check_output(["git","show","315d20a4c:src/Alias29Alphabet.lean"],text=True)
totals = Counter()
grids = {}
digest = sha256()
B = 1<<96
for s,(u,b,L,t) in enumerate(cases):
    name,r = {0:("top",255),1:("second",255),2:("middle",1445),8:("last",2025)}[b]
    bits = int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)",src)[1],16)
    hist = Counter(tuple((bits>>(16*i+4*j))%16 for j in range(4)) for i in range(r))
    assert all(max(v)<L-1 and sum(v)==t for v in hist)
    weights = Counter()
    for v,f in hist.items():
        for mask in product(range(2),repeat=4):
            p = tuple(L-1 if m else x for x,m in zip(v,mask,strict=True))
            weights[p] += (-1)**sum(mask)*f
    prefix = Counter(tuple(x+1 for x in v) for v in hist for _ in range(hist[v]))
    points = list(product(range(L),repeat=4))
    for j in range(4):
        for p in points:
            if p[j]:
                prefix[p] += prefix[p[:j]+(p[j]-1,)+p[j+1:]]
    grids[s] = (weights,prefix.copy())
    for j in range(4):
        prefix = Counter({p:prefix[p]-prefix[p[:j]+(p[j]+1,)+p[j+1:]] for p in points})
    assert all(prefix[p]==weights[p] for p in points)
    dense = sparse = 0
    for x,y in product(range(L),repeat=2):
        fields = []
        for z,w in product(range(L),repeat=2):
            a = weights[x,y,z,w]
            assert not a or max(x,y)==L-1 or x+y<=t
            # A unique synthetic low payload tests order independently of evaluateList.
            tag = 1+w+L*(z+L*(y+L*x))
            fields.append((abs(a)<<73)+((a<0)<<72)+tag if a else 0)
        assert all(0<=v<B for v in fields)
        n = sum(v<<(96*j) for j,v in enumerate(fields))
        compact = 0
        for j in reversed(range(L*L)):
            v = (n>>(96*j))%B
            if v:
                compact = B*compact+v
        keep = list(filter(bool,fields))
        assert [(compact>>(96*j))%B for j in range(len(keep))]==keep
        assert compact>>(96*len(keep))==0
        dense += len(fields)
        sparse += len(keep)
        digest.update(f"{s} {x} {y} {compact:x}\n".encode())
    print(s,dense,sparse)
    totals.update(dense=dense,sparse=sparse)
print(totals,digest.hexdigest())
