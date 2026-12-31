"""Group the first four FullLow shapes by entrant."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderCenter2752 import table,base

def audit(shape):
    t=table(int(shape>0),4-shape)
    groups=defaultdict(list)
    for i,key in enumerate(sorted(t)):
        groups[base(key>>36)].append((base(key%(1<<36)),t[key],i))
    assert sorted(i for g in groups.values() for _,_,i in g)==list(range(len(t)))
    digest=sha256()
    steps=Counter()
    for k in range(29):
        scaled={c:[v*a**k for a,v,i in g] for c,g in groups.items()}
        steps['inner']+=len(t)
        collapsed={c:sum(g) for c,g in scaled.items()}
        for m in range(29-k):
            powers={c:c**m for c in scaled}
            raw=sum(powers[c]*v for c,g in scaled.items() for v in g)
            value=sum((c**m)*v for c,v in collapsed.items() if (m==0 or c) and v)
            steps['raw']+=len(t)
            steps['live']+=sum(1 for c,v in collapsed.items() if (m==0 or c) and v)
            steps['rows']+=1
            steps['maxBits']=max(steps['maxBits'],value.bit_length())
            assert raw==value and 0<=value<1<<(768*(1+k+m))
            if shape==0 and m:
                assert not value
            digest.update(value.to_bytes((k+m+1)*96,'little'))
    print(digest.hexdigest())
    print(shape,len(t),len(groups),sum(v==0 for v in t.values()),steps,digest.hexdigest(),flush=True)

for shape in range(4):
    audit(shape)
