"""Replay ordered low and column positions for the sparse front bins."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
import subprocess
tables=[]
for i in range(34):
    text=subprocess.check_output(['git','show',f'3ebc95883:src/Uniform2752InteriorBandSieveBinsData{i}.lean']).decode()
    tables.append(literal_eval(text.split('def rows : Rows :=')[1].split('theorem')[0].strip()))
keys=[(i,m,e,r) for i,rows in enumerate(tables) for m,e,r in rows]
cols=[tuple(c for c,v in pairs) for i,m,e,r in keys for l,pairs in r]

def pack(w,xs):
    assert all(0<=x<1<<w for x in xs)
    return sum(x<<(w*i) for i,x in enumerate(xs))
def pages(w,xs,base):
    out=[(pack(w,xs[j:j+64])<<12)+base+j//64 for j in range(0,len(xs),64)]
    def read(j):
        return (out[j//64]>>(12+w*(j%64)))&((1<<w)-1)
    assert list(map(read,range(len(xs))))==xs
    return out,read

freq=Counter(cols)
order=sorted(freq,key=lambda t:(-freq[t],t))
code={t:j for j,t in enumerate(order)}
patterns=sorted(set(tuple(l for l,_ in rows) for i,m,e,rows in keys))
assert len(patterns)==185 and len(code)==1459
lowwords,low=pages(129,[sum(1<<j for j in ls) for ls in patterns],3600)
colwords,col=pages(75,[pack(5,[c+1 for c in t]) for t in order],3700)
assert all(len(t)<=15 for t in order)
def columns(j):
    z=col(j)
    while z:
        assert z%32
        yield z%32-1
        z>>=5

def encode(i,m,e,rows,k):
    z=0
    for _,lst in reversed(rows):
        j=code[tuple(c for c,v in lst)]
        if j<2**k-1:
            z=(z<<k)+j
        else:
            z=(((z<<11)+j)<<k)+(1<<k)-1
    b=patterns.index(tuple(l for l,_ in rows))
    return (((z<<8)+b)<<12)+102*i+3*m+e

def verify(k):
    payload=[]
    for i,m,e,rows in keys:
        z=encode(i,m,e,rows,k)
        payload.append(z)
        assert divmod(z%4096,102)==(i,3*m+e)
        mask=low((z>>12)%256)
        z>>=20
        words=[0]*21
        for l,lst in rows:
            for c,v in lst:
                assert 0<=l<129 and 0<=c<21 and 0<v<1<<288
                words[c]+=v<<(288*l)
        got=[]
        while mask:
            l=mask.bit_length()-1
            mask-=1<<l
            j=z%(1<<k)
            z>>=k
            if j==(1<<k)-1:
                j=z%2048
                z>>=11
            got.append((l,[(c,(words[c]>>(288*l))%2**288) for c in columns(j)]))
        assert z==0 and got==rows
    allwords=lowwords+colwords+payload
    assert len(set(z%4096 for z in allwords))==len(allwords)
    raw=''.join(hex(z)+', ' for z in allwords).encode()
    print(k,len(raw),max(len(hex(z)) for z in allwords),sha256(raw).hexdigest())
for k in range(2,9):
    verify(k)
print(len(keys),len(cols),sum(map(len,cols)))
