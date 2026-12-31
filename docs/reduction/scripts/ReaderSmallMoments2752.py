"""Compare all SmallV wide dots with two triangular recurrences."""
from collections import Counter
from hashlib import sha256
import re
import subprocess

assert __debug__
stats = Counter()
digest = sha256()
R = 1 << 192
B = 1 << 600
X,Y = 12321,10000


def source(mod):
    return subprocess.check_output([
        "git","show",f"315d20a4c:src/Uniform2754Small{mod}.lean"
    ],text=True)


def tagged(expr):
    n,z = re.search(r"read 192 (\d+) 0x([0-9a-f]+)",expr).groups()
    z = int(z,16)
    v = out = 0
    for i in range(int(n)):
        z,t = divmod(z,4)
        if t == 3:
            z,w = divmod(z,256)
            z,v = divmod(z,1 << w)
        elif t < 2:
            v = t << 48
        assert v < R
        out += v << (192*i)
    assert z == 0
    return out


seed = source("Seed")
repeat = tagged(seed.split("def data")[0])
low = {}
for s,k,expr in re.findall(r"^ \| (\d+), (\d+) => (.+)$",seed,re.M):
    low[int(s),int(k)] = (repeat if expr == "reusedWord0" else
                          0 if expr == "0x0" else tagged(expr))
assert len(low) == 54


def moments(v,a,b):
    n = len(v)-1
    if n < 9:
        return {}
    d = {(0,0):v[0]}
    for k in range(1,n+1):
        stats["pure"] += len(v)-1
        v = [15*X*u + Y*w for u,w in zip(v,v[1:])]
        d[k,0] = v[0]
    for m in range(1,n+1):
        for k in range(n-m+1):
            r = b*d[k+1,m-1]
            l = (15*b-a)*X*d[k,m-1]
            assert 0 <= l <= r
            d[k,m] = r-l
            stats["mixed"] += 1
    return d


def packed(v,a,b):
    n = len(v)-1
    if n < 9:
        return {}
    base = 1 << 896
    z = sum(x << (896*(n-i)) for i,x in enumerate(v))
    pure = 0
    for i in range(n,-1,-1):
        pure = pure*base + (z >> (896*i))
        if i:
            z = (15*X*(z >> 896)+Y*z) % (1 << (896*i))
            stats["packed pure"] += 1
    d = {}
    for m in range(n+1):
        i = n-m
        for k in range(i+1):
            d[k,m] = (pure >> (896*(i-k))) % base
        if i:
            pure = b*(pure % (1 << (896*i))) - (15*b-a)*X*(pure >> 896)
            assert 0 <= pure < (1 << (896*i))
            stats["packed mixed"] += 1
    return d


def advance(n,u,date,word):
    skip = 4 if date == 0 else {16:3,32:2,64:1}[u] if date == 1 else 0
    b = 16 - 2**skip
    a = 24*(4-skip)-b
    shape = 4-skip if date < 8 else 5
    r = [255]*4 + [1445,2025]
    r = r[shape]
    p = [0,u,u,2*u-1,32*u-31][date] if date < 5 else 1
    q = [u-1,u-1,u-1,2*(u-1),32*(u-1)][date] if date < 5 else 1
    v = [(word >> (256*i)) % (1 << 256) for i in range(n+1)]
    d = moments(v,a,b)
    assert d == packed(v,a,b)
    result = 0
    for k in range(n+1):
        N = n-k
        z = 0
        for m in range(N+1):
            j = k+m
            if j <= 8:
                h = low[shape,k] >> (192*9*m)
                den = r*(16*r)**k*(32768*r)**m
            else:
                h = (15+R)**k*(a+b*R)**m
                den = 16**k*32768**m
            total = sum(((h >> (192*i))%R)*v[i]*X**(j-i)*Y**i for i in range(j+1))
            if j > 8:
                assert total == d[k,m]
                stats["wide"] += 1
                stats["terms"] += j+1
            den *= Y**j
            raw = (total+den-1)//den
            assert raw <= 2**256
            z = z*B+raw
        target = 0
        for w in range(N+1):
            limb = ((1+4*B)**w * (q+p*B)**(N-w)*z >> (600*N))%B
            den = q**(N-w)*111**w
            assert 5**w*(p+q)**(N-w)*2**256 < B
            target = max(target,(limb*100**w+den-1)//den)
        assert target < 2**256
        result += target << (256*k)
    return result


for n in range(1,29):
    src = source(f"V{n}")
    vals = {"t16_11":int(re.search(r"t16_11 : Nat := (0x[0-9a-f]+)",src)[1],16)}
    for key,load,u,date,prev in re.findall(
            r"private def (\w+) : Nat := eval% deriveWord (\d+) (\d+) (\d+) (\w+)",src):
        assert int(load) == n
        vals[key] = advance(n,int(u),int(date),vals[prev])
        digest.update(f"{n} {key} {vals[key]:x}\n".encode())
        stats["calls"] += 1
    assert len(vals) == 22
print(stats,digest.hexdigest())
