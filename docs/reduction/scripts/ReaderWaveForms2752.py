"""Recover all Wave caps and gaps from the index alone."""
from hashlib import sha256
import subprocess

assert __debug__


def source(name):
    return subprocess.check_output(["git","show",f"315d20a4c:src/Alias29Wave{name}.lean"],text=True)


def work(w,h):
    x = 0
    for i in range(1,h+1):
        x = 2*x+min(w,1<<i)
    return x


def minimum(q,c,h):
    best = c+q*h
    for j in range(h):
        slope = (1<<h)-c-q*((1<<(h-j))-1)
        if slope<=0:
            continue
        w = max(1<<j,(q*j*(1<<h))//slope+1)
        if w<1<<(j+1):
            best = min(best,w-1)
    return best


def window(q,m,n,w):
    if not n or w>1024:
        return min(w,m[n])
    return min(w,m[n],(q+window(q,m,n-1,2*w))//2)


def gap(q,m,n):
    values = ( (j,(m[n-j]+q*((1<<j)-1))>>j) for j in range(min(n,11)+1))
    return min(v for j,v in values if (v+1)<<j<=2048)


caps = gaps = ""
for q in range(28,74):
    m = [q]
    z = q
    for n in range(1,46):
        b,h = min((minimum(q,m[n-i],i),i) for i in range(1,min(11,max(1,n-1))+1))
        assert b<4096 and m[n-h]*min(b+1,1<<h)+q*work(b+1,h)<(b+1)<<h
        m.append(b)
        z += (b+(h<<12))<<(16*n)
    a = 0
    for n in range(1,35):
        v = gap(q,m,n)
        assert 0<=v<2048 and window(q,m,n,v+1)<v+1
        a += v<<(11*(n-1))
    caps += f"def cap{q} : ℕ := {z}\ntheorem valid{q} : valid {q} cap{q} := by decide +kernel\n"
    gaps += f"def gaps{q} : ℕ := {a}\ntheorem forecast{q} : Forecast {q} cap{q} gaps{q} := ⟨valid{q},by decide +kernel⟩\n"
for name,body in [("Numbers",caps),("Gaps",gaps)]:
    src = source(name)
    assert body in src, next((x for x in body.splitlines() if x not in src),name)
    print(name,len(body.encode()),sha256(body.encode()).hexdigest())
