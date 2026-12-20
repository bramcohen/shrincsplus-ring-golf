"""Recover the word laws by grouping explicit visits, sends and center runs."""
from collections import Counter
from itertools import product
from fractions import Fraction as Q

def live(start,mask):
    rows=Counter()
    for turns in product(range(2),repeat=4-start):
        d = next((start+i for i,x in enumerate(turns) if x),4)
        out = sum(1<<i for i in range(4)
                  if i<start or i>d or (i<d and mask>>i&1))
        rows[out,d==4]+=Q(1,2**len(turns))
    return rows

def grouped(start,mask):
    rows=Counter()
    for d in range(start,5):
        out = sum(1<<i for i in range(4)
                  if i<start or i>d or (i<d and mask>>i&1))
        rows[out,d==4]+=Q(1,2**(min(4,d+1)-start))
    return rows

for m in range(16):
    for j in range(5):
        assert live(j,m)==grouped(j,m)
        if j<4:
            rows=Counter({k:v/2 for k,v in grouped(j+1,m).items()})
            rows[15^(1<<j),False]+=Q(1,2)
            rows[15 if m>>j&1 else 15^(1<<j),False]+=Q(1,2)
            assert sum(rows.values())==Q(3,2)
print("80 live and 64 fresh laws")
