"""Standalone production arithmetic without the outer simulation imports.
The vacancy recurrence matches Uniform2754OutsideTripleInteriorWave.
"""
from functools import cache
@cache
def work(m,i):
    return 2*work(m,i-1)+min(m,2**i) if i else 0
@cache
def capacities(q):
    a=[q]; z=q
    for n in range(1,46):
        choices=[]
        for h in range(1,min(n,11)+1):
            m0=0;m1=1000
            while m0+1<m1:
                m=(m0+m1)//2
                if a[n-h]*min(m,2**h)+q*work(m,h)<m*2**h:m1=m
                else:m0=m
            choices.append((m0,h))
        m,h=min(choices)
        a.append(m)
        z+=(m+h*4096)*65536**n
    return a,z
def window(q,n,w):
    return min(w,capacities(q)[0][n],(q+window(q,n-1,2*w))//2 if n and w<=1024 else w)

def cap(R,H,k):
    # Order by ordinary rate. Both H and R weakly decrease in this order,
    # but H-R may invert, so take the k largest uplifts in each prefix.
    prior=0
    for i in range(1,len(R)+1):
        val=sum(R[:i])+sum(sorted((h-r for h,r in zip(H[:i],R[:i])),reverse=True)[:k])
        yield val-prior
        prior=val

