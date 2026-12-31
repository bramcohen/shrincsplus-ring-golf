"""Recover retained donor words from dated rates, action fees and one scale."""
from hashlib import sha1, sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from FrontPrices2752 import rows


def ceil(a, b):
    assert a >= 0 and b > 0
    return (a+b-1)//b


def replay(src, emit):
    for name, blob in [('Dated', 'ecc92b30f69890b9b7c914159e8e7c34a2bbc2da'),
                       ('Arithmetic', '1a741881290d1a9ffb79e9981bbeb0176de3e150'),
                       ('Donor', '6e9fdc270465432fab30623c41f2758dcc592edb')]:
        data = (src/f'Uniform2752Retained{name}.lean').read_bytes()
        assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest() == blob
    words = {}
    for line in data.decode().splitlines():
        if m := re.match(r'def donorRow(\d+) ', line):
            e = int(m[1])
        if m := re.match(r'  if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\) else', line):
            for b in range(2):
                words[e, int(m[1]), b] = int(m[3-b], 16)
    assert len(words) == 648
    alpha, unit = 2**25, 2**20
    shape = (1,2,4,8,17,42,76,250)
    bits = used = 0
    scales = []
    for e,j,b,_,word,(_,prices,_,_) in rows(src):
        p = [word >> (16*i) & 65535 for i in range(45)]
        old = words.pop((e,j,b))
        got = 0
        for t in range(36):
            if t <= j:
                if t == j:
                    y = [0]*10
                else:
                    y = ([alpha//2]*2 if p[t] else [0,alpha if p[t+1] else 0])+[0]*8
            else:
                charges = [max(32,v) for v in [p[t],p[t+1],p[t+9]] +
                           [max(p[t+9-i],p[t+10-i]) for i in range(1,8)]]
                g = [x*m for x,m in zip(charges[2:],shape,strict=True)]
                a = [old >> (26*(10*t+i)) & (2**26-1) for i in range(2,10)]
                f = min(v*unit//x for v,x in zip(a,g,strict=True))
                assert 0 < f < 2**27
                bits += f << used
                assert (bits >> used) == f
                used += 27
                scales.append(f)
                h = prices >> (89*t) & (2**89-1)
                y = [ceil(u*alpha*2**72,h) for u in charges[:2]] + [ceil(f*x,unit) for x in g]
            assert len(y) == 10 and all(0 <= v < 2**26 for v in y)
            got += sum(v << (26*(10*t+i)) for i,v in enumerate(y))
        assert got == old
    assert len(words) == 36 and all(j < 4 and b and not n for (_,j,b),n in words.items())
    assert len(scales) == 10134
    payload = f'{bits:0{(used+3)//4}x}'
    if emit:
        print(payload)
    else:
        print('words',648,'fields',648*360,'scales',len(scales),min(scales),max(scales))
        print('bits',used,'hex',len(payload),'sha256',sha256(payload.encode()).hexdigest())


if __name__ == '__main__':
    replay(Path(sys.argv[1]), '--emit' in sys.argv)
