"""Compare compact 11-bit prefix sweeps with the original 24-bit products."""

from collections import Counter
from hashlib import sha256
from itertools import product
import re
import subprocess

assert __debug__
source = subprocess.check_output(["git","show","315d20a4c:src/Alias29Alphabet.lean"],text=True)
digest = sha256()
stats = Counter()
for name,n,r in [("top",8,255),("second",7,255),("middle",9,1445),("last",8,2025)]:
    word = int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)",source)[1],16)
    def index(t,side):
        return sum(x*side**j for j,x in enumerate(t))
    entries = [tuple((word>>(16*i+4*j))%16 for j in range(4)) for i in range(r)]
    assert all(max(t)<n for t in entries)
    old = sum(1 << (24*index(t,17)) for t in entries)
    for j in range(4):
        old *= sum(1 << (24*i*17**j) for i in range(9))
    z = sum(1 << (11*index(t,n)) for t in entries)
    full = (1 << (11*n**4))-1
    for j in range(4):
        width = 11*n**j
        reps = full//((1 << (width*n))-1)
        for h in (1,2,4,8):
            if h<n:
                mask = reps*((1 << (width*(n-h)))-1)
                z += (z&mask) << (width*h)
    assert z.bit_length() == 11*(n**4-1)+r.bit_length()
    for t in product(range(n),repeat=4):
        a = (old >> (24*index(t,17))) % (1 << 24)
        b = (z >> (11*index(t,n))) % 2048
        assert a == b <= r
        stats["fields"]+=1
    digest.update(z.to_bytes((11*n**4+7)//8,"little"))
    print(name,n,r,old.bit_length(),z.bit_length())
    stats["old"] += old.bit_length()
    stats["packed"] += z.bit_length()
print(stats,digest.hexdigest())
