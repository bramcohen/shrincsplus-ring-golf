"""Check ordering divisors when center runs precede fresh marked choices."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
from collections import Counter

old = [(3,0,0,2),(12,1,0,3)]
new = [(7,0,0,1),(11,1,1,2),(15,0,1,4)]
count=0
for k in range(4):
    for n in range(5):
        dist = Counter({(15,0,0):Q(5,9)})
        for idx,opts in enumerate([old]*k+[new]*n):
            out=Counter()
            for (m,i,r),w in dist.items():
                for h,b,t,v in opts:
                    out[m&h,i+b,r+t]+=w*v/max(1,idx-k+1)
            dist=out
        via=Counter()
        for seq in product(*([old]*k+[new]*n)):
            m,i,r,w=15,0,0,Q(5,9)
            for h,b,t,v in seq:
                m,i,r,w=m&h,i+b,r+t,w*v
            via[m,i,r]+=w
            count+=1
        assert via == {z:w*factorial(n) for z,w in dist.items()}
print(count,"ordered center and fresh sequences")
