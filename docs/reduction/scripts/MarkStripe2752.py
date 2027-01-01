"""Replay sparse signed row witnesses against the original packed counts."""
from base64 import b85encode, b85decode
from hashlib import sha1, sha256
from itertools import product
from pathlib import Path
import re
import sys


def run(data):
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == '21d0e0fc757c573723a6c367771f7d61d9278e72'
    shifts = 1
    for j in range(4):
        shifts *= sum(1 << (24*h*17**j) for h in range(9))
    digest = sha256()
    for name,n,r in [('second',8,255),('middle',10,1445),('last',9,2025)]:
        word = int(re.search(r'def '+name+r' : Nat := (0x[0-9a-f]+)',data.decode())[1],16)
        hist = 0
        for j in range(r):
            digits = [(word >> (16*j+4*t))%16 for t in range(4)]
            hist += 1 << (24*sum(x*17**t for t,x in enumerate(digits)))
        counts = hist*shifts
        rows = {}
        for x,y,z in product(range(n+1),repeat=3):
            row = 0
            if 0 < min(x,y,z) and max(x,y,z)<n:
                for w in range(1,n):
                    chunk = (counts >> (6936*(z-1+17*(w-1)))) & ((1<<6936)-1)
                    v = (chunk >> (24*(x-1+17*(y-1)))) & ((1<<24)-1)
                    row += v << (1700*w)
            rows[x,y,z] = row
        raw = bytearray()
        targets = []
        for x,y,z in product(range(n),repeat=3):
            even,odd = [sum(rows[x+i,y+j,z+k] for i,j,k in product(range(2),repeat=3)
                            if (i+j+k)%2==parity) for parity in range(2)]
            p,q = even+(odd>>1700),odd+(even>>1700)
            targets.append((p,q))
            entries = []
            for w in range(n):
                v = ((p>>(1700*w))%(1<<1700))-((q>>(1700*w))%(1<<1700))
                if v:
                    assert abs(v)<2048
                    entries.append((w<<12)+((v<0)<<11)+abs(v))
            raw.append(len(entries))
            for t in entries:
                raw.extend(t.to_bytes(2,'little'))
        payload = b85encode(raw+bytes(-len(raw)%4))
        decoded = b85decode(payload)
        cursor = terms = maxmass = 0
        for p,q in targets:
            length = decoded[cursor]
            cursor += 1
            mass = 0
            for _ in range(length):
                t = int.from_bytes(decoded[cursor:cursor+2],'little')
                cursor += 2
                w,v = t>>12,t%2048
                assert w<n
                mass += v
                terms += 1
                if t&2048:
                    p += v<<(1700*w)
                else:
                    q += v<<(1700*w)
            assert p==q and mass<2**24
            maxmass = max(maxmass,mass)
        assert cursor==len(raw) and not any(decoded[cursor:])
        print(name,n**4,n**3,terms,maxmass,len(raw),len(payload))
        digest.update(payload+b'\n')
    print(digest.hexdigest())


if __name__ == '__main__':
    run(Path(sys.argv[1]).read_bytes())
