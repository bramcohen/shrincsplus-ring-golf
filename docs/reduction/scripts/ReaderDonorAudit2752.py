"""Replay the W23.DR payload from dated selection prices in actual dispatcher order."""
from base64 import b85encode, b85decode
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeEarlyPrices import ALPHA, dated

def encode(values):
    last = [0]*10
    buf = bytearray()
    for t,v in enumerate(values):
        i = t%10
        diff = v-last[i]
        last[i] = v
        code = 2*diff if diff>=0 else -2*diff-1
        assert 0<=code<2**27
        while True:
            code,byte = divmod(code,128)
            buf.append(byte+128*bool(code))
            if not code:
                break
    return b85encode(buf+bytes(-len(buf)%4))

def unpack(payload):
    raw = iter(b85decode(payload))
    values = []
    for t in range(360):
        code = 0
        for shift in range(0,28,7):
            b = next(raw)
            code |= (b & 127) << shift
            if b<128:
                break
        else:
            raise ValueError('unterminated difference')
        value = ((code>>1)^-(code&1)) + (values[t-10] if t>=10 else 0)
        assert 0<=value<=ALPHA
        values.append(value)
    padding = bytes(raw)
    assert len(padding)<4 and not any(padding)
    return values

source = subprocess.check_output(['git','show','1b6c24256:src/Uniform2752RetainedDonor.lean'],text=True)
rows = source.split('-- Begin rows\n')[1].split('-- End rows')[0]
ends = [1,2,3,4,5,8,13,20,33]
header = re.findall(r'^def donorRow(\d+) ',rows,re.M)
assert list(map(int,header)) == ends
assert re.findall(r'^  if e = (\d+) then donorRow(\d+) j b else$',rows,re.M)==[(e,e) for e in header]
pages = rows.split('def donorRow')[1:]
assert len(pages) == 10 and all(page.rstrip().endswith('\n  0') for page in pages)
assert all(re.findall(r'^  if j = (\d+) ',page,re.M) == list(map(str,range(36))) for page in pages[:-1])
arms = re.findall(r'^  if j = (\d+) then \(if b then (0x[0-9a-f]+) else (0x[0-9a-f]+)\) else$',rows,re.M)
assert len(arms)==9*36 and ALPHA==2**25
digest = sha256()
active = total = size = largest = 0
for number,(j,true,false) in enumerate(arms):
    e = ends[number//36]
    j = int(j)
    assert j==number%36
    for flag,word in [(True,true),(False,false)]:
        if flag and j<4:
            prices = [0]*360
        else:
            table = dated(32,29,e,j,flag)[5]
            assert len(table)==36 and all(len(s)==10 for s in table)
            prices = [v for s in table for v in s]
            active += 1
        payload = encode(prices)
        values = unpack(payload)
        assert values == prices
        assert int(word,16)==sum(v<<(26*t) for t,v in enumerate(values))
        digest.update(payload+b'\n')
        total += len(word)
        size += len(payload)
        largest = max(largest,len(payload))
print(active,'selection rows checked, 36 dates, 10 fields per date')
print(total,size,largest,digest.hexdigest())
