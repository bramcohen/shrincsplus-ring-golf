"""Check reconstruction of a stopped history from one contained sample and dates."""
from itertools import product
count = 0
for j in range(4):
    for y in product(range(2),repeat=j+2):
        for r in range(j+2):
            def box(x,r):
                if not r:
                    return {b for b in product(range(2),repeat=j+2) if b[0]!=0}
                return {b for b in product(range(2),repeat=j+2) if b[:r+1]==x[:r+1]}
            for x in box(y,r):
                assert box(x,r)==box(y,r)
                count += 1
print(count, "sample reconstruction checks")
