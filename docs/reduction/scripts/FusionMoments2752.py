"""Check the integral single-atom formula and count signed slot groups."""
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import sys
import re
import hashlib


@cache
def tree(r, n):
    if n == 0:
        return Counter({(0, 0, 0, 0): 1, (1, min(1, r), 0, max(r-1, 0)): -1})
    out = Counter()
    for (s, l, a, d), w in tree(r, n-1).items():
        for (t, b, h, e), z in tree(r, n-1).items():
            out[s or t, l+s, h+t, d+e+max(a, b)] += w*z
    return {k: v for k, v in out.items() if v}


@cache
def slot(H, cut):
    out = Counter()
    for turn in (False, True):
        r, l = cut[::-1] if turn else cut
        for (s, a, b, d), w in tree(H-2, 2).items():
            v = max(0, r-1), a
            out[(s, l == 0, r == 0), v[::-1] if turn else v, d+max(b, l-1)] += w
    return {k: v for k, v in out.items() if v}


def paths(heights, cut):
    rows = {((), cut, 0): 1}
    for H in heights:
        more = Counter()
        for (p, u, d), w in rows.items():
            for (s, v, e), z in slot(H, u).items():
                more[p+(s,), v, d+e] += w*z
        rows = {k: v for k, v in more.items() if v}
    return rows


early = paths((9, 8, 7, 6), (0, 0))
print(len(early), len({p for p,v,d in early}))
ends = Counter(v for p,v,d in early)
print(ends)
print(sum(n*len(paths((5,4,3,2), v)) for v,n in ends.items()))
data = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(data).hexdigest() == 'a6ebc654d1ecdac5d8fd3aead062e7d6451defcacb642324dda87a6479a63ee4'
G=1020*32400**2
for c, chunk in enumerate(data.decode().split('\n  [')[1:7]):
    vals=[]
    for h, line in enumerate(chunk.splitlines()[:29-c]):
        z, = re.findall('0x[0-9a-f]+',line)
        u=int(z,16)
        if u: assert f'* {G}^{78-c-h})' in line
        vals.append(u)
    sig=''
    while vals:
        sig += '+' if vals[0]>0 else '-' if vals[0]<0 else '0'
        vals=[b-256*G*a for a,b in zip(vals,vals[1:])]
    print(c,sig,sig.count('+'))

def check(L, U, V, a, b, x, y, shift, c, h):
    K = 32400
    def coefficient(f, i):
        return sum(comb(c,t)*comb(f,i-t)*a**(c-t)*b**t*x**(f-i+t)*y**(i-t)
                   for t in range(max(0,i-f), min(i,c)+1))
    actual = sum(comb(h,f)*K**(78-c-f)*coefficient(f,i) *
                 sum(comb(h-f,j)*shift**(h-f-j)*L**(78-i-j)*U**i*V**j
                     for j in range(h-f+1))
                 for f in range(h+1) for i in range(c+f+1))
    X = L*a+b*U
    Y = L*K*shift+K*V+L*x+y*U
    assert actual == (L*K)**(78-c-h)*X**c*Y**h


for c in range(6):
    for h in range(29-c):
        check(1020, 137, 0, 0, 4, 712, 0, 56, c, h)
        check(1020*32400, 0, 77, 23, 0, 0, 3, -77, c, h)
        check(1020*32400, 71, 1951, 311, 17, 613, 29, -91, c, h)
