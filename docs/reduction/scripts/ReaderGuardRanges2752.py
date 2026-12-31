"""Check first-row guard max sums by splitting the fixed-sum triples into faces."""
from collections import Counter
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderGuardMarginals2752.py")))
rect = p["rect"]
rows = {r[:3]:r[3] for r in p["rows"]}
limits = (11,13,22)
assert all(sum(r)==22 for r in rows)
stats = Counter()


def V(r):
    a,b,c = r
    return 1<<(48*(rect(a,b,c)+(b==13)*rect(a,13,0)))


def replace(r,i,x):
    return r[:i]+(x,)+r[i+1:]


def box(r):
    return 0 if min(r)<0 else rect(*r)


def fixed(r,i,v):
    return box(replace(r,i,v))-box(replace(r,i,v-1))


# Verify every prefix count used by the identities.
for a in range(12):
    for b in range(14):
        for c in range(23):
            assert rect(a,b,c)==sum(w for (d,e,f),w in rows.items() if d<=a and e<=b and f<=c)
double = [Counter() for _ in range(3)]
for i in range(3):
    j,k = (i+1)%3,(i+2)%3
    for t in range(limits[i]+1):
        events = Counter()
        for q,w in rows.items():
            if q[i]>=t:
                continue
            lo = max(0,23-t-q[k])
            hi = min(limits[j]+1,q[j],23-t)
            if lo<hi:
                val = w*V(replace(q,i,t))
                events[lo] += val
                events[hi] -= val
                stats["intervals"] += 1
        acc = 0
        for x in range(limits[j]+1):
            acc += events[x]
            assert acc>=0
            double[i][t,x] = acc
            stats["scan"] += 1
        assert acc+events[limits[j]+1]==0
for r,w in rows.items():
    yz = (11,r[1],r[2])
    h0 = w*V(r)
    h8 = box(yz)*V(r)
    stats["diagonal"] += 1
    for i in range(3):
        total = double[i][r[i],r[(i+1)%3]]
        h0 += total
        if i==0:
            h8 += total
        for v in range(r[i]+1,limits[i]+1):
            m = fixed(r,i,v)
            n = fixed(yz,i,v) if i else 0
            if m or n:
                val = V(replace(r,i,v))
                h0 += m*val
                h8 += n*val
                stats["single"] += 1
    direct = [0,0]
    for q,u in rows.items():
        t = tuple(map(max,r,q))
        direct[0] += u*V(t)
        direct[1] += u*V(replace(t,0,r[0]))
    assert direct==[h0,h8]
print(stats,stats["diagonal"]+stats["single"]+stats["intervals"],2*len(rows)**2)
