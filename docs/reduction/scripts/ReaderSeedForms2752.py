"""Recover all SmallSeed words from the reconstructed signed moment bases."""
from hashlib import sha256
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderSmallGroup2752.py")))
R = 1<<256
digest = sha256()
visits = fields = 0
for s,rows in p["raw_tables"].items():
    values = [[0]*(9-k) for k in range(9)]
    for x,y,h in rows:
        a = h
        for k,row in enumerate(values):
            b = a
            for m in range(len(row)):
                row[m] += b
                b *= y
                visits += 1
            a *= x
    for k,row in enumerate(values):
        z = 0
        for m,v in enumerate(row):
            assert 0<=v<R**(k+m+1)
            for i in range(k+m+1):
                v,c = divmod(v,R)
                assert c<1<<192
                z |= c<<(192*(9*m+i))
                fields += 1
        assert z==p["low"][s,k]
        digest.update(f"{s} {k} {z:x}\n".encode())
print(visits,fields,digest.hexdigest())
