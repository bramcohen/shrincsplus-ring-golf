"""Lossless source reconstruction of both signer code lists after W2 and W23 sharing."""
from hashlib import sha256
import re
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"5f12e83796:src/Sign{name}2752.lean"],text=True)


def code(src):
    return [(int(n),int(x,16)) for n,b in re.findall(r"blocks 32 (\d+) \[([^\]]+)\]",src)
            for x in b.split(",")]


def fields(blocks):
    return [v>>(32*i)&0xffffffff for n,v in blocks for i in range(n)]


def verify(src,words):
    digest = sha256(b"".join(x.to_bytes(4,"little") for x in words)).hexdigest()
    assert "Instruction SHA-256: "+digest in src
    pos = 0
    for n,v in code(src):
        assert sum(x<<(32*i) for i,x in enumerate(words[pos:pos+n]))==v
        pos += n
    assert pos==len(words)


old,new = source("Image"),source("LogCode")
a,b = code(old),code(new)
x,y = fields(a),fields(b)
assert (len(x),len(y))==(7964,8006)
changed = list(map(int,re.search(r"def changed : List Nat := \[([^\]]+)\]",new)[1].split(",")))
assert changed==[i for i in range(len(x)) if x[i]!=y[i]] and len(changed)==134
remaining = a+[block for i,block in enumerate(b) if i>=len(a) or a[i]!=block]
assert len(a)+len(b)-len(remaining)==86
baseline = sum(len(hex(v))-2 for n,v in remaining)
alphabet = bytes(i for i in range(33,127) if i not in (34,92))
seen = {}
digits = []
for v in x+[y[i] for i in changed]+y[len(x):]:
    if v in seen:
        q,r = divmod(seen[v],92)
        assert q<32
        digits.extend([60+q,r])
    else:
        seen[v] = len(seen)
        digits.extend(v//92**i%92 for i in range(4,-1,-1))
payload = bytes(alphabet[v] for v in digits)
tokens = iter(alphabet.index(c) for c in payload)
dictionary = []


def read():
    t = next(tokens)
    if t>=60:
        return dictionary[(t-60)*92+next(tokens)]
    for _ in range(4):
        t = t*92+next(tokens)
    assert t<2**32
    dictionary.append(t)
    return t


base = [read() for _ in range(7964)]
verify(old,base)
second = base.copy()
for i in changed:
    second[i] = read()
second.extend(read() for _ in range(42))
verify(new,second)
assert next(tokens,None) is None
print(baseline,len(seen),len(payload),baseline-len(payload),sha256(payload).hexdigest())
