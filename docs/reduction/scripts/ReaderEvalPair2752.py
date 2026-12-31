"""Check two-field multi for all possible counts and the actual FastRows grids."""
from collections import Counter
from hashlib import sha256
from itertools import product
import re
import subprocess

assert __debug__


def original(r,f):
    x = 2048*f
    fields = [max(0,2*x-2048*r)]
    for i in range(1,12):
        fields.append(min(max(0,2*x-(2048*r >> i)),max(0,(4096*r >> i)-x)))
    return sum(v << (136*i) for i,v in enumerate(fields))


def pair(r,f):
    if not f:
        return 0
    t = (r//f).bit_length()-1
    assert 0 <= t <= 10 and f*2**t <= r < f*2**(t+1)
    x = 2048*f
    y = 2048*r >> t
    lo,hi = 2*x-y,y-x
    assert 0 < lo <= x and 0 <= hi < x and lo+hi == x
    return (lo+(hi << 136)) << (136*t)


digest = sha256()
tested = 0
for r in (255,1445,2025):
    for f in range(r+1):
        v = pair(r,f)
        assert v == original(r,f)
        digest.update(f"{r} {f} {v:x}\n".encode())
        tested += 1
print(tested,digest.hexdigest())
source = subprocess.check_output(["git","show","315d20a4c:src/Alias29Alphabet.lean"],text=True)
stats = Counter()
for name,n,r in [("top",8,255),("second",7,255),("middle",9,1445),("last",8,2025)]:
    word = int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)",source)[1],16)
    counts = Counter(tuple(1+(word>>(16*i+4*j))%16 for j in range(4)) for i in range(r))
    points = list(product(range(n+1),repeat=4))
    for j in range(4):
        for t in points:
            if t[j]:
                counts[t] += counts[t[:j]+(t[j]-1,)+t[j+1:]]
    assert counts[(n,)*4] == r
    for t in points:
        f = counts[t]
        assert pair(r,f) == original(r,f)
        stats["cells"] += 1
        stats["nonzero"] += f>0
        stats["two nonzero"] += f>0 and (r%f != 0 or (r//f).bit_count() != 1)
print(stats)
