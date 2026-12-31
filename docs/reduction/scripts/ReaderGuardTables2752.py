"""Rebuild the FastPairs rectangle table and multiplicities from the guard alphabet."""
from collections import Counter
from hashlib import sha256
from itertools import product
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"cae8a714ff:src/Alias29{name}.lean"],text=True)


guard = int(re.search(r"def guard : Nat := (0x[0-9a-f]+)",source("Alphabet"))[1],16)
hist = Counter(((guard>>j)%16,(guard>>(j+4))%16,(guard>>(j+8))%256)
               for j in range(0,255*16,16))
assert all(x<12 and y<14 and x+y+z==22 for x,y,z in hist)
nodes = list(product(range(12),range(14),range(23)))
prefix = hist.copy()
updates = 0
for axis in range(3):
    for p in nodes:
        if p[axis]:
            prev = p[:axis]+(p[axis]-1,)+p[axis+1:]
            prefix[p] += prefix[prev]
            updates += 1
assert max(prefix.values())==255
rect = sum(prefix[p]<<(8*i) for i,p in enumerate(nodes))
keys = [(x,y,22-x-y) for x in range(12) for y in range(14) if x+y<=22]
assert len(keys)==165 and all(14*x+y==i+int(i>=153) for i,(x,y,z) in enumerate(keys))
mult = sum(hist[p]<<(8*i) for i,p in enumerate(keys))
original = re.findall(r"\((0x[0-9a-f]+) >>>",source("ContactsReplay"))
assert original==[hex(rect),hex(mult)]
print(updates,len(hist),sum(map(len,original)),sha256("\n".join(original).encode()).hexdigest())
