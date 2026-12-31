"""Verify both original guard scores using marginals and an additive factor."""
from collections import Counter
from pathlib import Path
import re
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderGuardHist2752.py")))
rect = p["rect"]
rows = [(*p["triple"](i),w) for i,w in enumerate(p["counts"]) if w]
marginals = [Counter() for _ in range(3)]
for d,e,f,w in rows:
    for m,x in zip(marginals,(d,e,f),strict=True):
        m[x] += w
D,E,F = marginals
T = sum(D.values())
assert T==sum(E.values())==sum(F.values())==255


def g(b,c):
    return (b==13)*rect(11,13,0)+rect(11,b,c)


G = sum(w<<(48*g(e,f)) for d,e,f,w in rows)
stats = Counter()
results = []
for a,b,c,u in rows:
    s = 48*T<<(48*((b==13)*rect(a,13,0)+rect(a,b,c)))
    for d,w in D.items():
        A = max(a,d)
        s += 8*w<<(48*((b==13)*rect(A,13,0)+rect(A,b,c)))
    for e,w in E.items():
        B = max(b,e)
        s += 8*w<<(48*((B==13)*rect(a,13,0)+rect(a,B,c)))
    for f,w in F.items():
        s += 8*w<<(48*((b==13)*rect(a,13,0)+rect(a,b,max(c,f))))
        s += 12*w<<(48*(rect(a,13,c)+rect(a,13,f)))
    value = (s<<24)+(8*(1+(1<<24))*G<<(48*g(b,c)))
    for d,e,f,w in rows:
        A,B,C = max(a,d),max(b,e),max(c,f)
        x = (B==13)*rect(A,13,0)+rect(A,B,C)
        y = rect(A,13,f)+rect(A,13,c)
        z = (B==13)*rect(a,13,0)+rect(a,B,C)
        value += 4*w*((1<<(48*x))+(1<<(48*y))+(1<<(48*z+24)))
    results.append(u*value)
    stats.update(full=3*len(rows),marginal=len(D)+len(E)+2*len(F),single=1)
it = iter(results)
indexed = [next(it) if w else 0 for w in p["counts"]]
assert next(it,None) is None
targets = list(map(int,re.findall(r"^theorem batch\d+ : block \d+ \d+ = (\d+) :=",p["src"],re.M)))
for j,(expected,target) in enumerate(zip(p["values"],targets,strict=True)):
    word = sum(indexed[16*j:16*j+16])
    assert word==expected
    assert sum(((word>>(24*i))%2**24)*(i//2)*(1020-i//2)*(1<<(64*(i%2))) for i in range(628))==target
print(list(map(len,marginals)),stats,len(rows),sum(stats.values())+len(rows),len(rows)**2*12)
