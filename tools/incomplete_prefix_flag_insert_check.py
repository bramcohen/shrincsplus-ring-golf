"""A flag is accepted exactly once, whether inserted before or after the tail."""
from itertools import product
count = 0
for n in range(5):
    for tail in product(range(4),repeat=n):
        for z in range(4):
            for a in range(16):
                def finish(used,l):
                    if len(set(l))!=len(l) or any((1<<v)&used for v in l):
                        return 0
                    return 1+(used|sum(1<<v for v in l))
                assert finish(a,(z,)+tail)==(0 if (1<<z)&a else finish(a|(1<<z),tail))
                count += 1
print(count, "flag insertion checks")
