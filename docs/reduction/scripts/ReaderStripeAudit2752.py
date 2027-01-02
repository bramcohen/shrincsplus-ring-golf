"""Compare the MarkStripe witness to inclusive sums using ReaderMoment's profile counter."""
from base64 import b85encode
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderMoment2752 import profiles

digest = sha256()
for label,n,r in [('second',8,255),('middle',10,1445),('last',9,2025)]:
    count = next(profiles(label,r,n-2))[-1]
    buf = bytearray()
    entries = largest = 0
    for x,y,z in product(range(n),repeat=3):
        row = []
        mass = 0
        for w in range(n):
            v = 0
            for i,j,k,l in product(range(2),repeat=4):
                pt = (x+i,y+j,z+k,w+l)
                if 0 < min(pt) and max(pt)<n:
                    v += (-1)**(i+j+k+l)*count[pt]
            if v:
                assert abs(v)<2048
                row.append((w<<12) | ((v<0)<<11) | abs(v))
                mass += abs(v)
        buf.append(len(row))
        for word in row:
            buf.extend(word.to_bytes(2,'little'))
        entries += len(row)
        largest = max(largest,mass)
    data = b85encode(buf+bytes(-len(buf)%4))
    digest.update(data+b'\n')
    print(label,n**4,n**3,entries,largest,len(data))
print(digest.hexdigest())
