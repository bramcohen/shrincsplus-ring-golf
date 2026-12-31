"""Reconstruct the retained Raw declarations at the arithmetic repair."""
import base64
import hashlib
import re
import subprocess

assert __debug__
source = subprocess.check_output([
    "git", "show", "b24ab5a60:src/Uniform2752RetainedArithmeticData.lean"
], text=True)
lines = re.findall(r"^def a\d+_.*?\n", source, re.M)
assert len(lines) == 612 and "".join(lines) in source
pattern = r"def a(\d+)_(\d+)_(\d) : Raw := ⟨0x([a-f0-9]+), 0x([a-f0-9]+), 0x([a-f0-9]+), front(\d+)⟩\n"
fees = {}
ends = []
rows = []
for line in lines:
    e,j,t,a,b,g,f = re.fullmatch(pattern,line).groups()
    if int(e) not in ends:
        ends.append(int(e))
    a,b,g,f = int(a,16),int(b,16),int(g,16),int(f)
    assert a < 2**308 and b < 2**3916 and g < 65536 and f < 59
    x = a + (g << 308) + (f << 324)
    for i in range(44):
        fee = (b >> (89*i)) % (1 << 89)
        index = fees.setdefault(fee,len(fees))
        assert index < 16384
        x += index << (330 + 14*i)
    rows.append(x)


def pack(items, width):
    value = sum(v << (i*width) for i,v in enumerate(items))
    n = (width*len(items)+31)//32
    return base64.b85encode(value.to_bytes(n*4,"little"))


def unpack(blob, n, width):
    value = int.from_bytes(base64.b85decode(blob),"little")
    assert value >> (width*n) == 0
    return [(value >> (i*width)) % (1 << width) for i in range(n)]


def chunks(items, width):
    return [pack(items[i:i+128],width) for i in range(0,len(items),128)]


def read(blobs, n, width):
    return [x for i,blob in enumerate(blobs)
            for x in unpack(blob,min(128,n-128*i),width)]


dictionary = chunks(list(fees),89)
records = chunks(rows,946)
keys = [(e,j,t) for e in ends for j in range(36) for t in range(1+(j>=4))]
table = read(dictionary,len(fees),89)
for key,x,line in zip(keys,read(records,612,946),lines,strict=True):
    e,j,t = key
    a = x % (1 << 308)
    g = (x >> 308) % 65536
    f = (x >> 324) % 64
    b = sum(table[(x >> (330+14*i)) % 16384] << (89*i) for i in range(44))
    assert line == f"def a{e}_{j}_{t} : Raw := ⟨0x{a:x}, 0x{b:x}, 0x{g:x}, front{f}⟩\n"
data = b"\n".join(dictionary+records)+b"\n"
assert b'"' not in data and b'\\' not in data
print(ends,len(fees),len(dictionary),len(records))
print(len("".join(lines).encode()),len(data),hashlib.sha256(data).hexdigest())
