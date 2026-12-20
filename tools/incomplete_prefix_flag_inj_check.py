"""Check that the marked positions determine the returns and have unique flags."""
from itertools import product
count = 0
for a,b in product(range(-1,10), repeat=2):
    targets = set()
    sources = set()
    if a >= 0:
        targets.add((10,1024))
        sources.add((a,0))
    if b >= 0:
        targets.add((10,0))
        sources.add((b,2**b))
    chosen = targets | sources
    flags = {(i==10, j<512 if i==10 else j!=0) for i,j in chosen}
    assert len(chosen) == len(flags) == 2*len(targets)
    assert targets == {z for z in chosen if z[0]==10}
    count += 1
print(count, "paired flag injections checked")
