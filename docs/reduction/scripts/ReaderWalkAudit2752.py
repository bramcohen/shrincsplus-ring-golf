"""Join the existing bin, rounding and three-walk checks from aggregate data alone."""
from ast import literal_eval
from base64 import b85encode
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import sys

# Pinned, inspected FrontRound2752 at 1c37db3f2. Use walk and trial only.
source = Path(sys.argv[1])
if sha256(source.read_bytes()).hexdigest() != '2832429657ed3fc273422752df1925ec827e83462c7d070fc23c817a21fbc01d':
    raise ValueError('wrong FrontRound source')
reader = runpy.run_path(str(source))
walk, trial = reader['walk'], reader['trial']

B = 1 << 288
L = B**129
sizes = {}
gaps = [set() for _ in range(102)]
for z in range(7):
    ref = f'3ebc95883:src/Uniform2752InteriorBandSieveAggData{z}.lean'
    text = subprocess.check_output(['git','show',ref],text=True)
    defs = re.findall(r'^def d([0-2])([0-2]) .* := (.*)$',text,re.M)
    assert len(defs) == 9
    for h,e,line in defs:
        prev = 4386
        for k,v in literal_eval(line):
            assert 0 <= k < prev and 0 < v < 2**50
            prev = k
            m,g = divmod(k,129)
            key = (m,int(e),7*int(h)+z)
            sizes[key] = sizes.get(key,0) + (v << (288*g))
            if (m,g) != (3,0):
                gaps[3*m+int(e)].add(g)
gaps = list(map(sorted,gaps))

bins = []
E = [1]+[0]*128
for i in range(30):
    assert sum(E) == 109**i
    rev = sum(v << (288*(128-d)) for d,v in enumerate(E))
    current = []
    for key,gs in enumerate(gaps):
        m,e = divmod(key,3)
        if not gs or m < i:
            continue
        rows = {}
        for c in range(21):
            w = sizes.get((m-i,e,c),0)
            p = ((w >> (288*i)) << (288*i)) * rev
            z = ((p//L)*B + (p%L)%(B-1)) & ((1 << (288*(1+gs[-1])))-1)
            while z:
                low = (z.bit_length()-1)//288
                value = z >> (288*low)
                rows.setdefault(low,[]).append((c,value))
                z -= value << (288*low)
        if rows:
            current.append((m,e,sorted(rows.items(),reverse=True)))
    bins.append(current)
    new = [0]*129
    for d,value in enumerate(E):
        for shift,weight in [(4,63),(8,31),(16,15)]:
            new[min(128,d+shift)] += value*weight
    E = new

exact,rounded,blocks = sha256(),sha256(),sha256()
count = size = largest = 0
for r in (30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66):
    total = 0
    for i in range(30):
        word,xs = walk(r,i,gaps,bins)
        exact.update(word.to_bytes(6048,'little'))
        y = trial(word,288,(len(xs)+1)//2,91*26**i) << (288*21*min(i,7))
        total += y
        count += 1
        if i%3 == 0:
            block = 0
        block += y
        if i%3 == 2:
            raw = bytearray()
            for t in range(168):
                x = (block >> (288*t)) % B
                n = (x.bit_length()+7)//8
                assert n <= 28
                raw.append(n)
                raw.extend(x.to_bytes(n,'little'))
            payload = b85encode(raw + bytes(-len(raw)%4))
            blocks.update(payload+b'\n')
            size += len(payload)
            largest = max(largest,len(payload))
    rounded.update(total.to_bytes(6048,'little'))
assert exact.hexdigest() == '4e63d42fb586eefa0ee0828e3f5f7b20593740c32c49db8b755e5b708925e528'
assert rounded.hexdigest() == '41a92f49774c106949b752693ed0f79cc11231cd423eeb5563cac0b854234b2e'
assert blocks.hexdigest() == 'd1d58e47d0391ccdfd189496d1da5e71d64dc9bfc6bae107bbcfc03f467f76f8'
print(count,exact.hexdigest(),rounded.hexdigest())
print(size,largest,blocks.hexdigest())
