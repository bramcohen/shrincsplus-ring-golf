"""Check the live Product guard on constant lanes and equal fee columns."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ReaderGuard2752 as RG
C=RG.C

text=C.page("CellCommon")
base=C.Q(*(int(re.search(r'guardBase1'+k+r' : ℕ := (\d+)',text)[1]) for k in ('Num','Den')))
g=C.guard_inputs(text)
seen={}
digest=sha256()
stats=Counter()
for q in range(9,28):
    for k,rows in enumerate(C.guard_fees(q,*g,base)):
        fees=[sum(v<<(RG.W*i) for i,v in enumerate(col)) for col in zip(*rows)]
        if not k:
            assert all(row==rows[0] for row in rows)
        if k>=4:
            assert all(len(set(row))==1 for row in rows)
        for d in range(int(k==0),10-k):
            for h in range(10-k-d):
                for w in range(10-k-d-h):
                    n=q-k-d
                    f=n-h-w
                    v=RG.packed(fees,h,w,f)
                    if not k:
                        a=RG.counts(h,w,f)
                        x=C.ceildiv(sum(x*y for x,y in zip(a,rows[0])),1664**n<<204)
                        z=x*RG.ONES
                        tag=(0,h,w,f)
                        stats['scalar']+=1
                    elif k>=4:
                        z=sum(C.ceildiv(r[0],1<<204)<<(RG.W*i) for i,r in enumerate(rows))
                        tag=(k,q)
                        stats['column']+=1
                    else:
                        z=v
                        tag=(k,q,d,h,w)
                        stats['full']+=1
                    assert seen.setdefault(tag,z)==z==v
                    digest.update(f'{q} {k} {d} {h} {w} {z:x}\n'.encode())
print(stats,len(seen),sum(t[0]==0 for t in seen),digest.hexdigest())
print(stats['full'],stats['scalar'],stats['column'],digest.hexdigest())
