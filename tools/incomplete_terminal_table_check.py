"""Sum ordered histories over the common target to recover a one-word table."""
from fractions import Fraction as Q
from collections import Counter
from math import factorial
from itertools import product

nwords=3
for k,n in product(range(3),repeat=2):
    raw,table=Counter(),Counter()
    for j in range(nwords):
        def opts(new):
            for y in range(nwords):
                for tag in range(2 if new else 1):
                    yield (15 if y<j else 13, y==j,tag,Q(1+tag,nwords))
        dist=Counter({(15,0,0):Q(1,nwords)})
        for i in range(k+n):
            out=Counter()
            for (m,s,r),w in dist.items():
                for h,b,t,v in opts(i>=k):
                    out[m&h,s+b,r+t]+=w*v/max(1,i-k+1)
            dist=out
        table.update(dist)
        for row in product(*(opts(i>=k) for i in range(k+n))):
            m,s,r,w=15,0,0,Q(1,nwords)
            for h,b,t,v in row:
                m,s,r,w=m&h,s+b,r+t,w*v
            raw[m,s,r]+=w
    assert raw=={x:y*factorial(n) for x,y in table.items()}
print("9 conditional word tables")
