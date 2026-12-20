"""Support and price of every explicit mask and run outcome."""
from itertools import product
from fractions import Fraction as Q
from collections import Counter
for paid in (False,True):
    sums=Counter()
    for m in range(16):
        p=Q(m+1,136)
        for j in range(4):
            sums[15^(1<<j),False]+=p/2
            sums[15 if m>>j&1 else 15^(1<<j),False]+=p/2
        for start in range(int(not paid),5):
            for d in range(start,5):
                mask=sum(1<<i for i in range(4) if i<start or i>d or (i<d and m>>i&1))
                n=min(d+1,4)-start+(start>0)
                sums[mask,d==4]+=p/2**n
    assert all(m<16 for m,_ in sums)
    assert sum(sums.values())==6+paid
    print(paid,len(sums),"supported outcomes")
