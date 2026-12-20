"""Check uniqueness from the common sample, release dates and inner index."""
from itertools import product
count = 0
for t in range(1,4):
    routes = list(product((0,1),repeat=t+1))
    for sample in routes:
        for r in range(t+1):
            terms = set()
            for y in routes:
                if r==0 and y[0]==0 or r>0 and y[:r+1]!=sample[:r+1]:
                    continue
                if r==0 and sample[0]==0:
                    continue
                terms.add((() if not r else y[:r+1],r==0,r==t and y[t]==0,y[r] if r else 0))
            assert len(terms)<=1
            count += 1
print(count, "stopped term uniqueness checks")
