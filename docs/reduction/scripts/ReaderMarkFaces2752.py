"""Accumulate marked magnitudes on the top faces of a packed histogram."""
from collections import Counter
from hashlib import sha256
from itertools import product
import re
import subprocess

assert __debug__
src = subprocess.check_output(["git","show","315d20a4c:src/Alias29Alphabet.lean"],text=True)
digest = sha256()
stats = Counter()
for name,n,r in [("second",7,255),("middle",9,1445),("last",8,2025)]:
    raw = int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)",src)[1],16)
    side = n+1
    entries = [tuple((raw >> (16*i+4*j))%16 for j in range(4)) for i in range(r)]
    assert all(max(x)<n for x in entries)
    def offset(x):
        return 11*sum(v*side**j for j,v in enumerate(x))
    z = sum(1 << offset(x) for x in entries)
    full = (1 << (11*side**4))-1
    expected = Counter(entries)
    for j in range(4):
        w = 11*side**j
        reps = full//((1 << (w*side))-1)
        face = (reps*((1 << w)-1)) << (w*n)
        assert z & face == 0
        additions = sum(z << (w*h) for h in range(1,n+1))
        z += additions & face
        for point,amount in list(expected.items()):
            expected[point[:j]+(n,)+point[j+1:]] += amount
        assert z == sum(amount << offset(point) for point,amount in expected.items())
        assert max(expected.values()) <= r
    grid = list(product(range(side),repeat=4))
    count = Counter(tuple(x+1 for x in p) for p in entries)
    for j in range(4):
        for p in grid:
            if p[j]:
                count[p] += count[p[:j]+(p[j]-1,)+p[j+1:]]
    for j in range(4):
        count = {p:count[p]-count.get(p[:j]+(p[j]+1,)+p[j+1:],0) for p in grid}
    for point in grid:
        mag = (z>>offset(point))%2048
        signed = (-1)**point.count(n)*mag
        assert signed == count[point]
        stats["fields"] += 1
        stats["nonzero"] += mag>0
        stats["negative"] += signed<0
        digest.update(f"{name} {point} {signed}\n".encode())
    print(name,z.bit_length())
print(stats,digest.hexdigest())
