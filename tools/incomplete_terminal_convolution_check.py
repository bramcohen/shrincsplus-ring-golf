"""Convolve repair counts by failed slot and marking degree."""
from itertools import product
from math import comb
from collections import Counter
rho = (0,1,1,3,8,27,84)
for mask in range(16):
    slots=[i for i in range(4) if (mask>>i)&1]
    via=Counter({(0,0):1})
    for i in slots:
        new=Counter()
        for (m,r),w in via.items():
            for n in range(1,7-m):
                for k in range(n+1):
                    new[m+n,r+k]+=w*rho[n]*comb(n,k)*(i+1)**k
        via=new
    direct=Counter()
    for lengths in product(range(1,7),repeat=len(slots)):
        if sum(lengths)>6:
            continue
        for flags in product(range(2),repeat=sum(lengths)):
            weight=1
            t=0
            for i,n in zip(slots,lengths):
                weight*=rho[n]*(i+1)**sum(flags[t:t+n])
                t+=n
            direct[sum(lengths),sum(flags)]+=weight
    assert direct==via
print("16 masks through degree six")
