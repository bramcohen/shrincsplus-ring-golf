"""Compute all SmallBuilt payloads, group signed terms and check all Series.low moments."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess

assert __debug__
pilot = runpy.run_path(str(Path(__file__).with_name("ReaderSmallSparse2752.py")))
seed = subprocess.check_output(["git","show","315d20a4c:src/Uniform2754SmallSeed.lean"],text=True)


def read(line):
    if line=="0x0":
        return 0
    if line=="reusedWord0":
        line = seed.split("def data")[0]
    n,z = re.search(r"read 192 (\d+) 0x([0-9a-f]+)",line).groups()
    z = int(z,16)
    v = out = 0
    for j in range(int(n)):
        z,tag = divmod(z,4)
        if tag==3:
            z,w = divmod(z,256)
            z,v = divmod(z,1<<w)
        elif tag<2:
            v = tag<<48
        assert v < 1<<192
        out |= v<<(192*j)
    assert z==0
    return out


low = {(int(s),int(k)):read(line) for s,k,line in
       re.findall(r"^ \| (\d+), (\d+) => (.+)$",seed,re.M)}
assert len(low)==54
R = 1<<256
digest = sha256()
stats = Counter()
tables = {}
raw_tables = {}


def combine(rows):
    if len(rows)<2:
        return rows
    mid = len(rows)//2
    l,r = combine(rows[:mid]),combine(rows[mid:])
    out = []
    i = j = 0
    while i<len(l) and j<len(r):
        if l[i][:2]==r[j][:2]:
            h = l[i][2]+r[j][2]
            if h:
                out.append((*l[i][:2],h))
            i += 1
            j += 1
        elif l[i][:2]<r[j][:2]:
            out.append(l[i])
            i += 1
        else:
            out.append(r[j])
            j += 1
    return out+l[i:]+r[j:]



for s,(u,b,L,cut) in enumerate(pilot["cases"]):
    weights,cdf = pilot["grids"][s]
    top = L-1
    start = max(0,4-s)

    def fields(p):
        def quick(lo,hi,visit):
            if visit<4 and p[visit]!=top:
                return 0
            return cdf[tuple(x if lo<=i<hi else top for i,x in enumerate(p))]

        def streak(i,j):
            copies = 2**(i if j==4 else 3-j+i)
            return copies*quick(i,j,j)

        a = sum(streak(0,j) for j in range(4))
        v = streak(0,4)
        c = d = 0
        for i in range(start,4):
            c += 8*(quick(0,0,i)+quick(i,i+1,4))
            c += sum(streak(i+1,j)//2 for j in range(i+1,4))
            d += streak(i+1,4)//2
        return a,v,c,d

    grouped = Counter()
    raw = []
    for p,w in sorted(weights.items()):
        if not w:
            continue
        a,v,c,d = fields(p)
        assert max(a,v,c,d)<1<<18 and abs(w)<1<<23
        code = a+(v<<18)+(c<<36)+(d<<54)+((w<0)<<72)+(abs(w)<<73)
        digest.update(f"{s} {p} {code:024x}\n".encode())
        raw.append((a+R*v,c+R*d,w))
        grouped[a+R*v,c+R*d] += w
    table = [(x,y,w) for (x,y),w in grouped.items() if w]
    assert combine(raw)==sorted(table)
    tables[s] = table
    raw_tables[s] = raw
    print(s,len(raw),len(grouped),len(table))
    for k in range(9):
        for m in range(9-k):
            ref = sum(((low[s,k]>>(192*(9*m+i)))%(1<<192))*R**i for i in range(k+m+1))
            for rows in (raw,table):
                result = sum(w*x**k*y**m for x,y,w in rows)
                assert result==ref,(s,k,m,result,ref)
            stats.update(raw=len(raw),grouped=len(table),checks=1)
print(stats,digest.hexdigest())
