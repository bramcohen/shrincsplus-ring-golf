"""Verify a prefix and suffix computation of the g1 contribution for each live guard row."""
from pathlib import Path
import runpy

assert __debug__
p = runpy.run_path(str(Path(__file__).with_name("ReaderGuardMarginals2752.py")))
rows,rect = p["rows"],p["rect"]
U = {(d,f):48*rect(d,13,f) for d in range(12) for f in range(23)}
equal = [sum(w<<U[d,f] for x,e,f,w in rows if x==d) for d in range(12)]
prefix = [sum(w<<U[d,f] for x,e,f,w in rows if x<=d) for d in range(12)]
suffix = [[0]*23 for d in range(13)]
for d in reversed(range(12)):
    for f in range(23):
        suffix[d][f] = suffix[d+1][f]+(equal[d]<<U[d,f])
hits = 0
results = []
for a,b,c,u in rows:
    grouped = (prefix[a]<<U[a,c])+suffix[a+1][c]
    direct = sum(w<<(U[max(a,d),c]+U[max(a,d),f]) for d,e,f,w in rows)
    assert grouped==direct
    results.append(4*u*grouped)
    hits += 1
prefix_visits = sum(12-x for x,e,f,w in rows)
print(hits,prefix_visits,len(rows)+prefix_visits+12*23+hits,hits**2)
