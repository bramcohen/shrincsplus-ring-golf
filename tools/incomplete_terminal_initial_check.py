"""Start distribution on a fixed number of incoming centers, no marking charge."""
from itertools import product
from collections import Counter

opts = [(3,0,2),(7,1,4),(15,1,5)]
dist = Counter({(15,0):7})
for k in range(7):
    full = Counter()
    for seq in product(opts,repeat=k):
        m,i,w=15,0,7
        for h,b,v in seq:
            m,i,w=m&h,i+b,w*v
        full[m,i]+=w
    assert dist==full
    out=Counter()
    for (m,i),w in dist.items():
        for h,b,v in opts:
            out[m&h,i+b]+=w*v
    dist=out
print("1093 center sequences")
