"""Lossless source tokens for the WarmPolicyData2752 planes and run codes."""
import re
import subprocess
from hashlib import sha256

assert __debug__
src = subprocess.check_output(["git","show","315d20a4c:src/WarmPolicyData2752.lean"],text=True)
body = src[src.index("def planes"):src.index("end WarmPolicyData2752")]
planes,data = [[int(x,16) for x in re.findall("0x[0-9a-f]+",s)] for s in body.split("def data")]
assert (len(planes),len(data)) == (312,747)
digits = []
q = []
next_id = 1
for word in planes:
    assert word < 1 << 100
    for j in range(10):
        x = (word >> (10*j)) % 1024
        if x == 0:
            digits.append(0)
        elif x == next_id:
            digits.append(1)
            next_id += 1
        elif len(q)>=10 and x == q[-10]:
            digits.append(2)
        elif x == q[-1]:
            digits.append(3)
        else:
            assert 0 < x < next_id
            digits.extend((4+x//85,x%85))
        q.append(x)
assert next_id == 747
plane_bytes = len(digits)
colors = [0,1,2,4,5,6,8,9,10]
gaps = [1,2,14,6,5,3,4,30,12]
for z in data:
    hi = 256
    while z:
        lo = (z>>4)%256
        c = colors.index(z%16)
        assert lo < hi
        if hi-lo in gaps:
            digits.append(9*gaps.index(hi-lo)+c)
        else:
            n = 9*lo+c
            digits.extend((81,n//85,n%85))
        hi = lo
        z >>= 12
    digits.append(82)
assert all(0<=x<85 for x in digits)
encoded = bytes(33 if x==57 else x+35 for x in digits)
assert not set(encoded).intersection(b'"\\')
tokens = iter(57 if x==33 else x-35 for x in encoded)
u = []
fresh = 1
for _ in range(3120):
    t = next(tokens)
    if t==1:
        y = fresh
        fresh += 1
    elif t>=4:
        y = 85*(t-4)+next(tokens)
    else:
        y = 0 if t==0 else u[-10 if t==2 else -1]
    u.append(y)
out = [sum(u[i+j]<<(10*j) for j in range(10)) for i in range(0,len(u),10)]
rows = []
for _ in range(747):
    hi,z,shift = 256,0,0
    while (t:=next(tokens)) != 82:
        if t==81:
            lo,c = divmod(85*next(tokens)+next(tokens),9)
        else:
            lo,c = hi-gaps[t//9],t%9
        z += (16*lo+colors[c])<<shift
        shift += 12
        hi = lo
    rows.append(z)
assert next(tokens,None) is None and out==planes and rows==data
actual = "def planes : Array Nat := #[\n  "+",\n  ".join(map(hex,out))+"]\n\n"
actual += "def data : Array Nat := #[\n  expand "+",\n  expand ".join(map(hex,rows))+"]\n\n"
assert actual == body
print(len(body.encode()),plane_bytes,len(encoded)-plane_bytes,len(encoded),sha256(encoded).hexdigest())
