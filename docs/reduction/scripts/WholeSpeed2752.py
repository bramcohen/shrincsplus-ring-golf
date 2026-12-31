"""Separate serial launch latency, proof CPU and singleton speed. Units are microseconds."""
from fractions import Fraction as F
from hashlib import sha256
def exact(x):
    return str(F(x))
def display(x):
    return f'{float(x):.6f}'
def curve():
    T=36000000000
    flat=60640995204
    tr14=68895733065
    for n,H in [(189,9191855000),(283,9191855000),(499,19941022000)]:
        L=9400000*n
        for B in [flat,tr14]:
            v=F(B,T-L)
            s=F(2*H,2*(T-L)-B+H) if B==flat else 0
            caps=[F(2*T-B-D0,2*n*10**6) for D0 in [0,6774910000,8100130000]]
            yield n,B,L,v,s,*caps
rows=list(curve())
for row in rows:print(*map(display,row))
print(sha256(''.join(' '.join(map(exact,r))+'\n' for r in rows).encode()).hexdigest())
