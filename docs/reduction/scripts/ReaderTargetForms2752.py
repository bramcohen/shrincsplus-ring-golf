"""Recover all exact column targets from numerator and small exponent data."""
from hashlib import sha256
import re
import subprocess

assert __debug__
src = subprocess.check_output(["git","show","cae8a714ff:src/Uniform2752ColumnsTargets.lean"],text=True)
body = src[src.index("  | 0, 8 =>"):src.index("  | _, _ => (0, 0, 0)")]
values = re.findall(r"(\d+)/(\d+)",body)
assert len(values)==99
payload = []
for u,v in values:
    n = int(v)
    assert n>0
    a = b = 0
    while n%2==0:
        n //= 2
        a += 1
    while n%5==0:
        n //= 5
        b += 1
    assert n in (1,41) and a<512 and b<32
    payload.append((int(u),a+512*b+16384*int(n==41)))
it = iter(payload)
rebuilt = ""
for k,start,end in [(0,8,26),(1,11,24)]:
    for i in range(start,end+1):
        terms = []
        for _ in range(3):
            numerator,t = next(it)
            a,b,c = t%512,(t//512)%32,t//16384
            denominator = 2**a*5**b*41**c
            terms.append(f"{numerator}/{denominator}")
        rebuilt += f"  | {k}, {i} => ("+", ".join(terms)+")\n"
assert next(it,None) is None and rebuilt==body
print(len(body.encode()),len(str(payload)),sum(t>=16384 for u,t in payload),sha256(body.encode()).hexdigest())
