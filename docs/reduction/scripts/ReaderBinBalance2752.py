"""Compare an aggregate sparse support test with all the per-column identities."""
from ast import literal_eval
import subprocess
tables=[]
for i in range(34):
    text=subprocess.check_output(['git','show',f'3ebc95883:src/Uniform2752InteriorBandSieveBinsData{i}.lean']).decode()
    tables.append(literal_eval(text.split('def rows : Rows :=')[1].split('theorem')[0].strip()))
keys=[(i,m,e,r) for i,rows in enumerate(tables) for m,e,r in rows]
cols=[tuple(c for c,v in pairs) for i,m,e,r in keys for l,pairs in r]
mask=(1<<288)-1
lookups=attempts=nonzero=checks=0
for i,m,e,rows in keys:
    ref=[0]*21
    assert all(a>b for (a,_),(b,_) in zip(rows,rows[1:]))
    for l,pairs in rows:
        assert l<129 and len(dict(pairs))==len(pairs)
        for c,v in pairs:
            assert 0<=c<21 and 0<v<=mask
            ref[c]+=v<<(288*l)
        n=len(pairs)
        lookups+=n*(n+1)//2+(21-n)*n
        attempts+=21
        nonzero+=n
    total=sum(ref)
    actual=sum(sum((ref[c]>>(288*l))&mask for c,v in pairs)<<(288*l) for l,pairs in rows)
    assert actual==total
    for c in range(21):
        assert ref[c]==sum(dict(pairs).get(c,0)<<(288*l) for l,pairs in rows)
    for l,pairs in rows:
        for c,v in pairs:
            assert actual-(((ref[c]>>(288*l))&mask)<<(288*l))<total
            checks+=1
print(len(keys),len(cols),attempts,lookups,nonzero,checks)
