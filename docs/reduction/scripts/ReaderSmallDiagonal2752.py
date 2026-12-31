"""Compare every SmallV selection limb with scalar triangles."""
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


def diagonal(row,p,q):
    assert p <= 4*q
    pure = []
    while row:
        pure.append(row[0])
        stats["pure"] += len(row)-1
        row = [v+4*w for v,w in zip(row,row[1:])]
    answer = []
    while pure:
        answer.append(pure[-1])
        numerators = [(4*q-p)*v+p*w for v,w in zip(pure,pure[1:])]
        assert all(x%4 == 0 for x in numerators)
        stats["mixed"] += len(numerators)
        pure = [x//4 for x in numerators]
    return answer[::-1]


def packed(z,N,p,q):
    assert p <= 4*q and max(5,p+q)**N * (1 << 258) < B
    r = 600*N
    pure = 0
    for i in range(N,-1,-1):
        pure = (pure << 600) + (z >> r)
        if i:
            z = ((z >> 600)+4*z) % (1 << r)
            r -= 600
            stats["packed pure"] += 1
    answer = []
    for i in range(N,-1,-1):
        answer.append(pure%B)
        if i:
            y = ((4*q-p)*(pure >> 600)+p*pure) % (1 << (600*i))
            assert y % 4 == 0
            pure = y >> 2
            stats["packed mixed"] += 1
    return answer[::-1]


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
    result = 0
    if date == 0:
        stats["initial calls"] += 1
    for k in range(n+1):
        N = n-k
        z = 0
        row = []
        for m in range(N+1):
            j = k+m
            if j <= 8:
                h = low[shape,k] >> (192*9*m)
                den = r*(16*r)**k*(32768*r)**m
            else:
                h = (15+R)**k*(a+b*R)**m
                den = 16**k*32768**m
            total = sum(((h >> (192*i))%R)*v[i]*X**(j-i)*Y**i for i in range(j+1))
            den *= Y**j
            raw = (total+den-1)//den
            assert raw <= 2**256
            z = z*B+raw
            row.append(raw)
            if date == 0:
                stats["initial raw"] += 1
                if m:
                    assert h == total == raw == 0
                    stats["removed terms"] += j+1
                else:
                    stats["initial kept"] += 1
        assert 0 <= p <= 4*q and 111*p <= 400*q
        guard = (B**N-1)//(B-1)*(B//2)
        lo = 11*q*(z//B)
        hi = (400*q-111*p)*(z%B**N)
        left = ((guard+lo-hi)&guard)==guard
        right = ((guard+hi-lo)&guard)==guard
        scores = [(400*q-111*p)*w-11*q*v for v,w in zip(row,row[1:])]
        assert left == all(s<=0 for s in scores)
        assert right == all(s>=0 for s in scores)
        if date:
            tag = "left" if left else "right" if right else "mixed"
            stats[tag+" rows"] += 1
            stats[tag+" saved"] += N if left or right else 0
        target = 0
        targets = []
        fast = diagonal(row,p,q)
        assert packed(z,N,p,q) == fast
        for w in range(N+1):
            limb = ((1+4*B)**w * (q+p*B)**(N-w)*z >> (600*N))%B
            assert limb == fast[w]
            if date == 0:
                assert limb == q**(N-w)*row[0]
                stats["initial limbs"] += 1
            stats["checks"] += 1
            den = q**(N-w)*111**w
            assert 5**w*(p+q)**(N-w)*2**256 < B
            targets.append((limb*100**w+den-1)//den)
            target = max(target,targets[-1])
        if date and not left and not right:
            assert 0 < p < 4*q
            pattern = "".join("+" if x>0 else "-" for x in scores if x)
            pattern = re.sub(r"(.)\1+", r"\1", pattern)
            slopes = [100*q*y-111*x for x,y in zip(fast,fast[1:])]
            stats[pattern+" rows"] += 1
            if pattern == "+-":
                peak = next((w for w,x in enumerate(slopes) if x <= 0),N)
                assert all(x>0 for x in slopes[:peak])
                assert all(x<=0 for x in slopes[peak:])
                assert targets[peak] == target
                stats["peak saved"] += N-(peak>0)-(peak<N)
            elif pattern == "-+":
                trough = next((w for w,x in enumerate(slopes) if x >= 0),N)
                assert all(x<0 for x in slopes[:trough])
                assert all(x>=0 for x in slopes[trough:])
                assert max(targets[0],targets[-1]) == target
                stats["trough saved"] += N-1
            else:
                assert pattern == "+-+"
                ndeg = N-1
                heads = scores[:]
                for i in range(1,N):
                    heads[i:] = [x+4*z for x,z in zip(heads[i-1:],heads[i:])]
                y = [v*(4*q-p)**i for i,v in enumerate(reversed(heads))]
                for i in range(1,N):
                    y[i:] = [p*x+z for x,z in zip(y[i-1:],y[i:])]
                assert y == [x*4**w for w,x in enumerate(reversed(slopes))]
                pat = re.sub(r"(.)\1+", r"\1", "".join("+" if x>0 else "-" for x in slopes if x))
                assert "-+-" not in pat
                if slopes[0]<0:
                    assert target == max(targets[0],targets[-1])
                    stats["trough2"] += 1
                    stats["trough2 saved"] += N-2
                elif any(v<0 for v in slopes):
                    i = next(i for i,x in enumerate(slopes) if x<0)
                    assert i and slopes[i-1]>0
                    assert target == max(targets[i],targets[-1])
                    stats["peak2"] += 1
                    stats["peak2 saved"] += N+1-len({i-1,i,i+1,N})
                else:
                    stats["positive"] += 1
                    assert min(heads) >= 0
                    stats["positive saved"] += N
                    assert target == targets[-1]
        if left:
            assert targets == sorted(targets,reverse=True) and targets[0] == target
        if right:
            assert targets == sorted(targets) and targets[-1] == target
        if date == 0:
            assert target == row[0]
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
