"""Rebuild all retained arithmetic leaves using the verified rank profiles."""
from pathlib import Path
from hashlib import sha1, sha256
import math
import re
import sys

src = Path(sys.argv[1])


def read(name, blob):
    raw = (src / f'Uniform2752Retained{name}.lean').read_bytes()
    assert sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest() == blob
    return raw.decode()


arith = read('Arithmetic', '1a741881290d1a9ffb79e9981bbeb0176de3e150')
rank = read('RankPacking', 'dac1cd3e799181b5a390f45d1e1a27b49778d3b0')
profiles = {}
for book, mask, data in re.findall(r'def data(\d+)_(\d+) : ℕ := (0x[0-9a-f]+)', rank):
    x = int(data,16)
    out = []
    while x:
        v = [(x >> (12+32*r)) % 2**32 for r in range(5)]
        out.append((x%4096, [(d%65536)+((d>>16)<<32) for d in v]))
        x >>= 172
    profiles[int(book),int(mask)] = out
assert len(profiles) == 64 and sum(map(len,profiles.values())) == 4953


def times(x, pair, keep):
    return (x*(pair%2**32) + ((x*(pair>>32)) << 800)) & keep


def rows(k, force, C, M, H):
    keep = (1 << (800*H))-1
    table = [[0]*16 for _ in range(C*M)]
    for i in range(16):
        for mult, v in profiles[k,i]:
            free = 0 if not k else sum(v[3:] if k == 1 else v[1:])
            assert sum(x%2**32 for x in v[1:]) < 2**32
            seed = times(mult, v[force+1], keep) if force >= 0 else mult
            for c in range(C):
                x = seed
                for m in range(M):
                    table[c*M+m][i] += x
                    x = times(x, free, keep)
                seed = times(seed, v[0], keep)
    return table


def digit(P, h, den):
    y = [(x >> (800*h)) % (1<<800) for x in P]
    for bit in (8,4,2,1):
        for j in range(16):
            if not j & bit:
                y[j] -= y[j+bit]
                assert y[j] >= 0
    return [((v<<320)+den-1)//den for v in y]


digest = sha256()
leaves = groups = 0
for r,k,N,H,M,op in re.findall(r'def r(\d+) := cell poly(\d+) (\d+) (\d+) (\d+) (.*?) t\d+',rank):
    r,k,N,H,M = map(int,(r,k,N,H,M))
    f = -1 if op == 'none' else int(op[-2])
    T = [int(x,16) for x in re.findall('0x[0-9a-f]+',re.search('def t'+str(r)+' .*',arith)[0])]
    C = [34,19,13,13][k]
    assert len(T) == C*M
    for idx,P in enumerate(rows(k,f,C,M,H)):
        c,m = divmod(idx,M)
        den = N*(16*N)**(c+m+(f>=0))*4096**m*math.factorial(m)
        w = max(8,62-3*c-2*m)+8
        x = 0
        for h in range(H):
            y = digit(P,h,den)
            e = max(0,max(y).bit_length()-w)
            assert e < 512
            a = sum(((v>>e)+((v!=0)<<w)) << ((w+1)*i) for i,v in enumerate(y))
            x += (a + (e << (16*(w+1)))) << ((16*(w+1)+9)*h)
            groups += 1
        assert x == T[idx], (r,idx)
        digest.update(f'{r} {idx} {x:x}\n'.encode())
        leaves += 1
    print('box',r,len(T),flush=True)
assert leaves == 2697
print('leaves',leaves,'groups',groups,'fields',groups*16,digest.hexdigest())
