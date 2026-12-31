"""Regenerate all 44 action fees, keeping only later ordinary slots."""
from pathlib import Path
from hashlib import sha256
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from FrontPrices2752 import rows, ENDS


def complete(n,r):
    if n == 1:
        return r << 72
    a,d = 0,65536
    for _ in range(n):
        a = a*a + (d//65536)*r*(2*a+d)
        d *= d
    return ((r<<72)*a+d-1)//d


def start(n,k):
    return n*k - n*(n-1)//2


src = Path(sys.argv[1])
cases = list(rows(src))
assert len(cases) == 612
words = []
ids = {}
bits = 0
n = 0
for e,j,b,_,word,(blocks,prices,guards,front) in cases:
    k = ENDS.index(e)
    off = start(j,35) if j < 4 else 134 + 2*start(j-4,31) + b*(35-j)
    assert n == 1126*k + off
    for t in range(j+1,36):
        v = prices >> (89*t) & (2**89-1)
        assert v < 2**87
        bits |= v << (87*n)
        n += 1
    assert blocks < 2**308 and guards < 2**16
    assert blocks % 2**56 == 0x3c78f1e0000000
    data = guards
    for z in range(2,11):
        x = blocks >> (28*z) & (2**28-1)
        code = ids.setdefault(x,len(ids))
        assert code < 1024
        data += code << (16+10*(z-2))
    words.append(data)
assert n == 10134
header = sum(x << (106*i) for i,x in enumerate(words))
dictionary = sum(x << (28*i) for x,i in ids.items())
assert len(ids) == 969
for i,(e,j,b,_,word,(blocks,prices,guards,front)) in enumerate(cases):
    k = ENDS.index(e)
    assert i == k*68 + (j if j < 4 else 2*j-4+b)
    pair = (header >> (106*i)) % 2**106
    assert pair % 2**16 == guards
    recovered = 0x3c78f1e0000000
    for z in range(2,11):
        code = (pair >> (16+10*(z-2))) % 1024
        recovered += ((dictionary >> (28*code)) % 2**28) << (28*z)
    assert recovered == blocks
    off = start(j,35) if j < 4 else 134 + 2*start(j-4,31) + b*(35-j)
    p = [word >> (16*t) & 65535 for t in range(46)]
    fields = []
    for t in range(44):
        if t < j:
            h = (max(p[t:t+2])*(1+bool(p[t]))) << 72
        elif t == j:
            h = 2**88
        elif t < 36:
            h = (bits >> (87*(1126*k+off+t-j-1))) % 2**87
        else:
            h = ((p[t]+p[t+1])<<72) + complete(44-t,max(p[t+2:]))
        assert h < 2**89
        fields.append(h)
    assert sum(x << (89*t) for t,x in enumerate(fields)) == prices
for x,width in [(bits,87*n),(header,106*612),(dictionary,28*len(ids))]:
    data = f'{x:0{(width+3)//4}x}'
    if '--emit' in sys.argv:
        print(data)
    else:
        print(width,len(data),sha256(data.encode()).hexdigest())
