"""Measure degree reduction with explicit scaling and support checks."""
from base64 import b85encode, b85decode
from hashlib import sha256
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
L = 1020*32400


def grid(stem, digest, n):
    data = (root/('Uniform2754RimArithmetic'+stem)).read_bytes()
    assert sha256(data).hexdigest() == digest
    src = data.decode()
    names = re.search(r'def grid : Cap.Grid := \[(.*)\]',src)[1].split(',')
    assert len(names)==10*(n+1)
    rows = {}
    for name, line in re.findall(r'private def (g\d+_\d+) : List ℤ := \[(.*)\]',src):
        i,j,c = int(name[1]),int(name[2]),int(name[4:])
        assert names[(j*(j+1)//2+i)*(n+1)+c]==name
        entries = [int(x,16) for x in line.split(',')]
        assert len(entries)==n+1-c
        rows[i,j,c]=entries
    assert len(rows)==8*(n+1)==len(names)-names.count('[]')
    return rows


a = grid('EndIntervalFresh28','9b6b96fd5152c8a0c5f717c6e4fc77191bdb42e6eb782d57596abc2b8c049d14',28)
b = grid('FusionEarly34DataClosed2752','c1d6e81525fcb41abc9e2289ece7bfaf34ba7032dda66adb217c6907e02d686f',34)
assert all(b[k][:-6]==[x*L**6 for x in row] for k,row in a.items())
for n, rows in [(34,b),(28,a)]:
    for trim in (False,True):
        pieces=[]
        count=0
        for (i,j,c),row in sorted(rows.items()):
            loss = (min(j,2) if i==0 else 3 if j<=2 else 4) if trim else 0
            raw=bytearray()
            for h,x in enumerate(row[:max(0,len(row)-loss)]):
                y,r=divmod(x,L**(n-c-h))
                assert r==0 and y>=0
                size=(y.bit_length()+7)//8
                raw.append(size)
                raw.extend(y.to_bytes(size,'big'))
                count+=1
            enc=b85encode(raw+bytes(-len(raw)%4))
            assert not any(ch in enc for ch in (b'"',b'\\'))
            pieces.append(enc)
            stream=b85decode(enc)
            for h,x in enumerate(row[:max(0,len(row)-loss)]):
                size=stream[0]
                assert int.from_bytes(stream[1:1+size],'big')*L**(n-c-h)==x
                stream=stream[1+size:]
            assert stream==bytes(len(stream)) and len(stream)<4
        print(n,trim,count,sum(map(len,pieces)),sha256(b'\n'.join(pieces)).hexdigest())
