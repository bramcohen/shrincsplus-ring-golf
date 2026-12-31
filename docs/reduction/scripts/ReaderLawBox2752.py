"""Round-trip the 14 LawBox lookup trees at the retained arithmetic repair."""
import base64
from collections import Counter
from hashlib import sha256
import re
import subprocess

assert __debug__
source = subprocess.check_output([
    "git", "show", "b24ab5a60:src/Uniform2752RetainedArithmeticData.lean"
], text=True)
counts = Counter()
digest = sha256()


def encode(x, w, height):
    buf = bytearray()
    for _ in range(height):
        marks = 0
        lengths = 0
        data = bytearray()
        for j in range(16):
            coeff = x % (1 << w)
            n = (coeff.bit_length()+7)//8
            assert n <= 9
            marks |= ((x >> w) & 1) << j
            lengths |= n << (4*j)
            data.extend(coeff.to_bytes(n, "little"))
            x >>= w+1
            counts["coefficients"] += 1
            counts["zero"] += coeff == 0
        exponent = x % 512
        x >>= 9
        counts["groups"] += 1
        if not (marks or lengths or exponent):
            buf.append(0)
            counts["empty"] += 1
        else:
            buf.append(1)
            buf.extend(exponent.to_bytes(2,"little"))
            buf.extend(marks.to_bytes(2,"little"))
            buf.extend(lengths.to_bytes(8,"little"))
            buf.extend(data)
    assert x == 0
    while len(buf) % 4:
        buf.append(0)
    return base64.b85encode(buf)


def decode(blob, w, height):
    buf = base64.b85decode(blob)
    pos = 0
    value = 0
    for h in range(height):
        flag = buf[pos]
        pos += 1
        if flag == 0:
            continue
        assert flag == 1 and pos+12 <= len(buf)
        e = int.from_bytes(buf[pos:pos+2],"little")
        marks = int.from_bytes(buf[pos+2:pos+4],"little")
        lengths = int.from_bytes(buf[pos+4:pos+12],"little")
        pos += 12
        assert e < 512
        group = e << (16*(w+1))
        for j in range(16):
            n = (lengths >> (4*j)) % 16
            assert n <= 9 and pos+n <= len(buf)
            v = int.from_bytes(buf[pos:pos+n],"little")
            pos += n
            assert v < 1 << w
            group += (v + (((marks >> j) % 2) << w)) << (j*(w+1))
        value += group << (h*(16*(w+1)+9))
    assert 0 <= len(buf)-pos <= 3 and not any(buf[pos:])
    return value


for b in range(14):
    spec = re.search(rf"def box{b} : LawBox := ⟨(\d+),(\d+),(\d+),\d+,t{b}⟩", source)
    C,H,M = map(int,spec.groups())
    row = re.search(rf"^def t{b} .*?$",source,re.M)[0]
    literals = re.findall(r"0x[0-9a-f]+",row)
    assert len(literals) == C*M
    counts["trees"] += len(row.encode())
    for i, word in enumerate(literals):
        c,m = divmod(i,M)
        width = max(8,62-3*c-2*m)+8
        x = int(word,16)
        payload = encode(x,width,H)
        assert decode(payload,width,H) == x
        assert b'"' not in payload and b'\\' not in payload
        digest.update(payload+b"\n")
        counts["inputs"] += 1
        counts["original"] += len(word)
        counts["packed"] += len(payload)
        counts["longest"] = max(counts["longest"],len(payload))
print(dict(counts))
print(digest.hexdigest())
