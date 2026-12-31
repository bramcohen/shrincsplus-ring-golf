"""Check exact order, multiplicities and full nominal widths of Alias29Alphabet."""
from collections import Counter
from hashlib import sha256
from itertools import product
import re
import subprocess

assert __debug__
src = subprocess.check_output(["git","show","5f12e83796:src/Alias29Alphabet.lean"],text=True)
sizes = [255,255,1445,2025,255]
names = ["top","second","middle","last","guard"]
params = [(7,8),(6,9),(8,12),(7,12),(11,22)]
digest = sha256()
old = packed = 0
for name,n,(cap,s) in zip(names,sizes,params,strict=True):
    if name=="guard":
        keys = [a+16*b+256*(22-a-b) for a,b in product(range(12),range(14)) if a+b<=22]
    else:
        keys = [a+16*b+256*c+4096*(s-a-b-c) for a,b,c in product(range(cap+1),repeat=3)
                if 0<=s-a-b-c<=cap]
    assert len(set(keys))==len(keys) and max(keys)<65536
    literal = re.search(rf"^def {name} : Nat := (0x[0-9a-f]+)$",src,re.M)[1]
    z = int(literal,16)
    counts = Counter((z>>(16*i))%65536 for i in range(n))
    assert set(counts)<=set(keys) and max(counts.values())<8
    data = sum(counts[key]<<(3*i) for i,key in enumerate(keys))
    index = value = 0
    for key in keys:
        repeat = data%8
        data >>= 3
        for _ in range(repeat):
            value |= key<<(16*index)
            index += 1
    assert data==0 and index==n and hex(value)==literal
    bank = sum(counts[key]<<(3*i) for i,key in enumerate(keys))
    digest.update((hex(bank)+"\n").encode())
    old += len(literal)
    packed += len(hex(bank))
    print(name,n,len(keys),len(counts),max(counts.values()),len(hex(bank)))
print(old,packed,digest.hexdigest())
