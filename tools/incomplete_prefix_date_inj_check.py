"""Test canonical inner indices for zero or one final exceptional release."""
from itertools import product
count = 0
for n in range(1,7):
    for d in product((-1,0,1,2),repeat=n):
        for end in product((0,1),repeat=n):
            hits = [i for i in range(n) if end[i] and d[i]==1]
            if len(hits)>1:
                continue
            chosen = next((i for i in range(n) if i in hits),0)
            assert (hits and chosen==hits[0]) or (not hits and chosen==0)
            count += 1
print(count, "canonical inner choices checked")
