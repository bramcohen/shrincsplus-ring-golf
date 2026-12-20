"""A marked update has two disjoint choices and increments the marking degree once."""
from collections import Counter
from itertools import product

opts = [(False,3,1,4),(False,8,0,5),(True,3,1,8),(True,7,0,1)]
dist = Counter({(15,0,0):1})
for n in range(6):
    full=Counter()
    for seq in product(opts,repeat=n):
        m,i,r,w=15,0,0,1
        for flag,h,b,v in seq:
            m,i,r,w=m&h,i+b,r+flag,w*v
        full[m,i,r]+=w
    assert dist==full
    out=Counter()
    for (m,i,r),w in dist.items():
        for flag,h,b,v in opts:
            out[m&h,i+b,r+flag]+=w*v
    dist=out
print("1365 ordered marked sequences")
