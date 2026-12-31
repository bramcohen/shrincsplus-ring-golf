"""Check lower moment divisibility and the interval widths for the Fusion candidate."""
from math import factorial
from pathlib import Path
import hashlib
import re
import sys

data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == 'a6ebc654d1ecdac5d8fd3aead062e7d6451defcacb642324dda87a6479a63ee4'
G=1020*32400**2
rows = {}
for c, chunk in enumerate(data.decode().split('\n  [')[1:7]):
    vals=[]
    for h, line in enumerate(chunk.splitlines()[:29-c]):
        z, = re.findall('0x[0-9a-f]+',line)
        u=int(z,16)
        if u: assert f'* {G}^{78-c-h})' in line
        vals.append(u)
    h=0
    while vals:
        rows[c,h]=vals[0]
        vals=[b-256*G*a for a,b in zip(vals,vals[1:])]
        h+=1

def falling(n):
    p=[1]
    for i in range(n):
        p=[a-i*b for a,b in zip([0]+p,p+[0])]
    return p

def coefficient(c,h):
    return sum(x*y*rows[i,j] for i,x in enumerate(falling(c))
               for j,y in enumerate(falling(h)))

for c in range(6):
    for h in range(29-c):
        assert coefficient(c,h)%(factorial(c)*factorial(h))==0
print(len(rows))
print(sum(abs(x).bit_length() for x in rows.values()),sum((factorial(c)*factorial(h)).bit_length()-1 for c,h in rows))
print(min((abs(x).bit_length()-(factorial(c)*factorial(h)).bit_length(),c,h) for (c,h),x in rows.items() if x))
print(max((abs(x).bit_length()-(factorial(c)*factorial(h)).bit_length(),c,h) for (c,h),x in rows.items() if x))
print([(k,rows[k].bit_length(),(factorial(k[0])*factorial(k[1])).bit_length()) for k in [(0,27),(5,23),(0,28)]])

W=255*4*16*(2**20*2025)**2
assert W < 2**76 and G<2**40 and 332*G<2**49
full=short=0
for (c,h),x in rows.items():
    bound=W*G**c*(332*G)**h
    assert abs(x)<=bound
    f=factorial(c)*factorial(h)
    odd=f//(f&-f)
    bits=(2*bound//odd).bit_length()
    assert 2**bits% (f&-f)==0
    assert 2**bits*odd>2*bound
    full+=(2*bound).bit_length()
    short+=bits
print(full,short,full-short)
