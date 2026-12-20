"""Increasing a repair-price coefficient can only increase the masked product."""
from itertools import product
from math import comb

def bill(mask,prices):
    poly={(0,0):1}
    for i in range(4):
        if (mask>>i)&1:
            result={}
            for (m,r),v in poly.items():
                for h in range(1,9-m):
                    for d in range(h+1):
                        pos=i+1+(h>1)
                        key=m+h,r+d
                        result[key]=result.get(key,0)+v*prices[h]*comb(h,d)*pos**d
            poly=result
    return poly

base=[0,1,1,3,8,27,84,4375,17500]
for mask,j in product(range(16),range(1,9)):
    hi=base.copy()
    hi[j]+=1
    upper=bill(mask,hi)
    assert all(v<=upper[k] for k,v in bill(mask,base).items())
print("128 masked price increases")
