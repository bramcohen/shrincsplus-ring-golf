"""Check the four Walk hot sums with both capped late lanes."""
from collections import Counter
from hashlib import sha256
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeWalkFees import hot


def basis(i,h):
    d = i+h
    z = max(0,3*h-i)
    for late in range(2):
        q = int(late == min(1,i))
        t = z*q + 4*i*int(late == min(1,max(0,i-1)))
        yield q, d*q, t, max(0,d-1)*t


def weights(x,t):
    if not t:
        return factorial(x),0,0,0
    b = factorial(x-1)
    return factorial(x), b*int(t in (1,2)), b*int(t in (2,3)), factorial(x-2) if t==2 else 0


def cells(n):
    for a in range(n+1):
        for b in range(n-a+1):
            yield a,b


def original(x,t):
    row = Counter()
    for (i,h,quiet),v in hot(x,t).items():
        row[i,h,int(i>int(not quiet))] += v
    return row


def pack(n,fees):
    f = factorial(n)
    # L1 bound on all digit products, including those not read.
    F = [[],[]]
    G = [[[],[]] for _ in range(4)]
    stride = 2*n+1
    for p,d in cells(n):
        for v in range(2):
            z = f//factorial(n-p-d)*fees[p,d,v]
            F[v].append((n-p+stride*(n-d),z))
    for i,h in cells(n):
        z = (f//(factorial(i)*factorial(h))) << (i+h)
        for v,row in enumerate(basis(i,h)):
            for r,y in enumerate(row):
                G[r][v].append((i+stride*h,z*y))
    def total(a):
        return sum(y for _,y in a)
    bits = 1+max(sum(total(F[v])*total(g[v]) for v in range(2)) for g in G).bit_length()
    def word(a):
        return sum(y << (i*bits) for i,y in a)
    left = list(map(word,F))
    sums = [sum(left[v]*word(g[v]) for v in range(2)) for g in G]
    for u,a in cells(n):
        x = n-u-a
        off = (n-u+stride*(n-a))*bits
        z = [(s >> off) % (1 << bits) for s in sums]
        for t in range(4 if x else 1):
            if t==2 and x==1:
                y = fees[u,a,0]+4*fees[u+1,a,1]+8*fees[u,a+1,0]+8*fees[u+1,a,0]
            else:
                y,rem = divmod(sum(b*c for b,c in zip(z,weights(x,t))), f*f)
                assert not rem
            yield u,a,t,y


def run():
    digest = sha256()
    count = 0
    rows = {(x,t):original(x,t) for x in range(29) for t in range(4 if x else 1)}
    for n in range(29):
        def fee(p,d,v):
            if p>25 or p==0 and v:
                return 0
            return int.from_bytes(sha256(f"{n}/{p}/{d}/{v}".encode()).digest(),"big")
        fees = {(p,d,v):fee(p,d,v) for p,d in cells(n) for v in range(2)}
        for u,a,t,y in pack(n,fees):
            x = n-u-a
            assert y == sum(z*fees[u+i,a+h,v] for (i,h,v),z in rows[x,t].items())
            digest.update(f"{n} {u} {a} {t} {y}\n".encode())
            count += 1
    print(count,digest.hexdigest())


if __name__ == "__main__":
    run()
