"""For each target word, first disagreement fixes exactly liveLen fair bits."""
from itertools import product
from collections import Counter

cases=0
for target in product(range(2), repeat=4):
    for start in range(5):
        counts = Counter()
        for bits in product(range(2),repeat=4-start):
            d = next((i for i in range(start,4) if target[i]!=bits[i-start]),4)
            n = min(4,d+1)-start
            fixed = tuple(target[i]^(i==d) for i in range(start,start+n))
            assert bits == fixed+bits[n:]
            counts[d]+=1
            cases+=1
        for d in range(start,5):
            assert counts[d]==2**(4-min(d+1,4))
print(cases,"centered turn paths")
