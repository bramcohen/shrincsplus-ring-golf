"""Losslessly encode the three surviving shared image words at 315d20a4c."""
from hashlib import sha256
import re
import subprocess

assert __debug__
src = subprocess.check_output(["git","show","315d20a4c:src/Alias29Images.lean"],text=True)
images = re.findall(r"^def code := unpack 32 (\d+) 0x([0-9a-f]+)$",src,re.M)
assert [int(n) for n,h in images]==[1357,3322,1843]
alphabet = bytes(i for i in range(33,127) if i not in (34,92))
assert len(alphabet)==92 and 2**32<=60*92**4
seen = {}
digits = []
for n,h in images:
    assert len(h)==8*int(n)
    for token in reversed(re.findall(".{8}",h)):
        v = int(token,16)
        if v in seen:
            q,r = divmod(seen[v],92)
            assert q<32
            digits.extend([60+q,r])
        else:
            seen[v] = len(seen)
            digits.extend(v//92**i%92 for i in range(4,-1,-1))
payload = bytes(alphabet[x] for x in digits)
stream = iter(alphabet.index(x) for x in payload)
words = []
for n,h in images:
    rebuilt = 0
    for i in range(int(n)):
        lead = next(stream)
        if lead<60:
            v = lead
            for _ in range(4):
                v = 92*v+next(stream)
            assert v<2**32
            words.append(v)
        else:
            v = words[92*(lead-60)+next(stream)]
        rebuilt |= v<<(32*i)
    assert f"{rebuilt:0{8*int(n)}x}"==h
assert next(stream,None) is None and len(words)==len(seen)<=32*92
print(len(words),sum(len(h) for n,h in images),len(payload),sha256(payload).hexdigest())
