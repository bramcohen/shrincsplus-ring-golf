"""Each run has a single activation status and the correct surviving-center bit."""
from itertools import product

count = 0
for x in range(2049):
    for bits in product(range(4),repeat=4):
        d=x
        arrivals=[]
        live = (x==0)
        for i,pair in enumerate(bits):
            a,b=divmod(pair,2)
            assert live == (d==0)
            dest=(2*d+a-b)%2049
            sibling=(1-2*b)%2049
            if d and (dest in (0,sibling) or (2*d+1-a-b)%2049==sibling):
                arrivals.append(i)
            live=dest==0
            d=dest
        assert len(arrivals)+(x==0)<=1
        if live:
            assert arrivals or x==0
        count+=1
print(count,"physical runs")
