"""Compare transposed FullLow rows to individual signed terms."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path('docs/reduction/scripts').resolve()))
from ReaderKeyTree2752 import plane,generate

def table(b,start):
    n,a,points=plane(b)
    weights=Counter()
    for p,key in zip(points,generate(b,start),strict=True):
        w=sum((-1)**sum(e)*a.get(tuple(x+y for x,y in zip(p,e)),0)
              for e in product(range(2),repeat=4))
        assert w and abs(w)<1<<23
        weights[key]+=w
    return weights

from hashlib import sha256

def base(pair):
    return (pair%(1<<18))+((pair>>18)<<768)

def audit(shape,b):
    t=table(b,0)
    groups=defaultdict(list)
    for i,key in enumerate(sorted(t)):
        groups[base(key%(1<<36))].append((base(key>>36),t[key],i))
    assert all(t.values()) and 0 in groups
    assert sorted(i for g in groups.values() for _,_,i in g)==list(range(len(t)))
    digest=sha256()
    steps=Counter()
    for m in range(29):
        scaled={a:[v*c**m for c,v,i in g] for a,g in groups.items()}
        steps['inner']+=len(t)
        collapsed={a:sum(g) for a,g in scaled.items()}
        for k in range(29-m):
            powers={a:a**k for a in scaled}
            raw=sum(powers[a]*v for a,g in scaled.items() for v in g)
            value=sum((a**k)*v for a,v in collapsed.items() if (k==0 or a) and v)
            steps['raw']+=len(t)
            steps['live']+=sum(1 for a,v in collapsed.items() if (k==0 or a) and v)
            steps['rows']+=1
            steps['maxBits']=max(steps['maxBits'],value.bit_length())
            assert raw==value and 0<=value<1<<(768*(1+k+m))
            digest.update(value.to_bytes((k+m+1)*96,'little'))
    print(digest.hexdigest())
    print(shape,len(t),len(groups),len(groups[0]),steps,digest.hexdigest(),flush=True)

if __name__=='__main__':
    for shape,b in [(4,2),(5,8)]:
        audit(shape,b)
