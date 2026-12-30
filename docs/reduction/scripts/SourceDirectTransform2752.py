"""Compare the direct cut polynomial with a state expansion, including rounding."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb

RATES = ((31, 30), (481, 480), (1, 1), (1, 1), (1, 1))


def bits(n):
    return range(min(1, n)+1)


def starts(q):
    for k in range(q+1):
        for x in range(q-k+1):
            for y in range(q-k-x+1):
                for z in range(q-k-x-y+1):
                    for f, m, h in product(bits(x), bits(y), bits(z)):
                        yield k, x, y, z, f, m, h


def price(k, n, t, j, g):
    if n >= 26 or g and j == k+n:
        return 0
    return ((k+2)**3+5*n+31*t+13*j+97*g) % 101


@cache
def picks(y, m):
    return tuple((a+b, a, comb(m, a)*comb(y-m, b)*4**a*2**b)
                 for a in range(m+1) for b in range(y-m+1))


def explicit(q, states, r, d):
    out = Counter()
    for (k,x,y,z,f,m,h), w in states.items():
        p = q-k-x-y-z
        for t, a, v in picks(y,m):
            for b, _, u in picks(z,h):
                for s in range(p+1):
                    n = t+b+s
                    v0 = w*v*u*comb(p,s)*r**s*d**(q-s)
                    for j in range(k+n+1):
                        for g in bits(k+n-j):
                            out[j,k+n-j,x,y-t,g,f,m-a] += v0*price(k,n,t,j,g)
    return +out


def project(q, states, r, d):
    # Key omits the homogenizing W exponent, fixed by q,k,x,y,e.
    out = Counter()
    for (k,x,y,z,f,m,h), w in states.items():
        p = q-k-x-y-z
        for b, _, u in picks(z,h):
            for s in range(p+1):
                out[k,x,f,m,y-m,b+s] += w*u*comb(p,s)*r**s*d**(q-s)
    return +out


@cache
def replace(y, m, p, r, d):
    # Monomials (L,V) in (1+2V+2L)^(y-m)(1+4V+4L)^m(d+rV)^p.
    row = Counter({(0,0): 1})
    for a,b,c in [(1,2,2)]*(y-m)+[(1,4,4)]*m+[(d,0,r)]*p:
        nxt = Counter()
        for (i,j), u in row.items():
            nxt[i,j] += a*u
            if b:
                nxt[i+1,j] += b*u
            nxt[i,j+1] += c*u
        row = nxt
    return tuple(row.items())


def change(q, table, r, d):
    out = Counter()
    for (k,x,f,m,i,e), w in table.items():
        y = i+m
        rows = replace(y,m,q-k-x-y-e,r,d)
        a = w*d**(k+x+m+i+e)
        for (t,v), weight in rows:
            c = k+e+t
            for j in range(c+1):
                for g in bits(c-j):
                    out[j,c-j,g,f,x-f,v] += a*weight*price(k,e+t,t,j,g)
    return +out


def first(table):
    out = Counter()
    for (k,x,f,m,i,v), w in table.items():
        for n, _, u in picks(i+m,m):
            out[k,x,f,v+n] += w*u
    return +out


def mix(q, states):
    out = Counter()
    for (k,x,y,z,f,m,h), w in states.items():
        p = q-k-x-y-z
        for t, _, u in picks(y+z,m+h):
            for b in range(p+1):
                out[k,x,f,t+b] += w*u*comb(p,b)
    return +out


def up(table, denom):
    return Counter({k: (w+denom-1)//denom for k,w in table.items()})


def check():
    digest = sha256()
    total = 0
    for q in range(10):
        states = Counter({s: 1+(j+1)**2%103 for j,s in enumerate(starts(q))})
        total += len(states)
        exact = project(q,states,*RATES[0])
        lower = exact
        upper = states
        for i, rate in enumerate(RATES[:-1]):
            following = RATES[i+1]
            states = explicit(q,states,*rate)
            exact = change(q,exact,*following)
            assert exact == project(q,states,*following)
            denom = rate[1]**q * 1024
            upper = up(explicit(q,upper,*rate),denom)
            lower = up(change(q,lower,*following),denom)
            assert lower <= project(q,upper,*following)
            digest.update(repr(sorted(exact.items())).encode("ascii"))
        assert first(exact) == mix(q,states)
        assert first(lower) <= mix(q,upper)
    print(total, digest.hexdigest())


if __name__ == "__main__":
    check()
