from pathlib import Path
from fractions import Fraction as F
from collections import Counter
def records(path):
 for line in path.open():
    us,*cs=line.split()
    q,t=map(int,cs[:2])
    if t>=2: yield (int(us),q,t),list(map(F,cs[2:]))
old=dict(records(Path('/tmp/primaryLower/moments')))
new=dict(pair for p in Path('/tmp/chainbinsTrue').glob('unpruned_*')for pair in records(p))
rat=[(a/b,(*k,d))for k,c in new.items()for d,(a,b)in enumerate(zip(c,old[k],strict=True))if b]
print(len(rat),[(float(r),k)for r,k in (min(rat),max(rat))])
print(len(new),sum(bool(a)and not b for k,c in new.items()for a,b in zip(c,old[k],strict=True)))
