"""Price disjoint conditional cuts and round-trip independent donor words."""
from base64 import b85encode, b85decode
from hashlib import sha1, sha256
from pathlib import Path
import re
import sys


def checked(path,digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    return [s.split() for s in data.decode().splitlines()]


def source(path,blob):
    data = path.read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == blob
    return data.decode()


def encode(x):
    raw = bytearray()
    for t in range(360):
        v = (x>>(26*t)) % 2**26
        prev = (x>>(26*(t-10))) % 2**26 if t>=10 else 0
        z = 2*(v-prev) if v>=prev else 2*(prev-v)-1
        while z>=128:
            raw.append(128+z%128)
            z //= 128
        raw.append(z)
    return b85encode(raw+bytes(-len(raw)%4))


def decode(payload):
    data = b85decode(payload)
    pos = x = 0
    for t in range(360):
        z = 0
        for h in range(4):
            digit = data[pos]
            pos += 1
            z += (digit%128) << (7*h)
            if digit<128:
                break
        else:
            raise ValueError('long delta')
        prev = (x>>(26*(t-10))) % 2**26 if t>=10 else 0
        v = prev+(z//2 if z%2==0 else -(z//2)-1)
        assert 0<=v<2**26
        x += v<<(26*t)
    assert len(data)-pos<4 and not any(data[pos:])
    return x


def run(root):
    rows = checked(root/'new','07c8d8e8a44404f058fe56d2a0c7ed18022254da9c70d50d541809f3f67f2d0c')
    cuts = checked(root/'cuts','095f2f2861e65ee1691c1627fe6db1e7b5f71e68ae9b2c683d1321d3b38f1f09')
    front = checked(root/'front.tsv','363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88')
    data = {r[1]:r for r in rows}
    guarded = {r[0]:int(r[7]) for r in cuts}
    assert sum(guarded.get(r[0],int(r[5])) for r in front)==16986704
    names = ['Uniform2752Retained'+s for s in ('Arithmetic','RankPacking','Donor')]
    assert not set(names).intersection(guarded)
    assert all(data[n][3]=='1b6c24256' for n in names)
    sizes = [int(data[n][6]) for n in names]
    arith,rank,donor = [source(root/'src'/(n+'.lean'),data[n][2]) for n in names]
    prior = source(root/'arith19','bc13ef4968e564d2ee25c2a4151d824a27965fb1')
    def defs(s):
        return re.findall(r'^def (?:t|box)\d+ .*',s,re.M)
    assert len(defs(arith))==28 and defs(arith)==defs(prior)
    assert data[names[1]][2]=='dac1cd3e799181b5a390f45d1e1a27b49778d3b0'
    assert len(re.findall(r'^def (?:data|indices)\d+_\d+ ',rank,re.M))==128
    words = re.findall(r'0x[0-9a-f]+',donor)
    assert len(words)==648
    payloads = [encode(int(s,16)) for s in words]
    assert all(decode(p)==int(s,16) for s,p in zip(words,payloads))
    print('Donor',sum(map(len,words)),sum(map(len,payloads)),max(map(len,payloads)),
          sha256(b''.join(p+b'\n' for p in payloads)).hexdigest())
    assert sum(map(len,words))-sum(map(len,payloads))>=900000
    print('Three suppliers',sizes,sum(sizes))
    saving = [2680000,350000,850000]
    for n,b,s in zip(names,sizes,saving):
        print(n,b,s,b-s,round(b*341/467)-(b-s))
    net = round(sum(sizes)*341/467)-(sum(sizes)-sum(saving))
    front_base = 3044956+2420572+4556883
    front_extra = 750000+300000+340000+120000+170000
    print('Conditional front',front_base,front_extra,'transport',net)
    for gap in (41110111,36576075):
        print('Gap',gap,'after base',gap-front_base-net,'after extras',gap-front_base-net-front_extra)


if __name__ == '__main__':
    run(Path(sys.argv[1]))
