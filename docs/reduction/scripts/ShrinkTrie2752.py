"""Enumerate nonzero date-three terms for (12,16), without their weights."""
from collections import Counter
from itertools import product
from pathlib import Path
import hashlib
import re

defs = (Path(__file__).resolve().parents[3] / 'src' /
        'Uniform2752FinalPProductCell12_16Defs.lean').read_text()
rows = defs.split('def quota12_16 :', 1)[1].split('| _ =>', 1)[0]
quota = {int(i): [int(s) for s, n in re.findall(r'\((\d+),(\d+),', row) if int(n)]
         for i, row in re.findall(r'\| (\d+) => (\[.*\])', rows)}
assert len(quota) == 13
rank = {s: i for i, s in enumerate(s for s in product(range(10), repeat=5) if sum(s) <= 9)}
assert len(rank) == 2002
addresses = Counter()
active = set()
keys = set()
for (k, x, y, h, w), r in rank.items():
    if k > 8:
        continue
    if h <= 4 and k+h <= 8 and w in (0, 9-k-x-y-h):
        for role in range(3 if h else 1):
            active.update(12*r+4*role+i for i in range(4))
    keys.add((k,x+y,h,w))
    n = 12-k-x-y-h
    # All coefficients of (30+31X)^(n-w) (1+2X)^w are positive.
    for t, l in product(range(n+1), range(h+1)):
        m = t+l
        if k+m > 8 or m > 4 or 12-n+t > 9:
            continue
        if (t,l) == (1,0):
            roles = [v for v,p in enumerate((n-w,w)) if p]
        else:
            roles = [2 if l == 1 else 0]
        rem, maxw = h-l, 9-k-x-y-m
        older = [0,maxw] if 0 < rem < maxw else [rem]
        for role, old, shift in product(roles, older, quota[min(12,12-n+w+t)]):
            addresses[12*rank[k,x,y,m,old]+4*role+shift] += 1
assert addresses.keys() <= active
print('supported', len(rank)-1, 'keys', len(keys), 'terms', sum(addresses.values()))
print('active', len(active), 'hit', len(addresses), 'cores', len({i//4 for i in addresses}))
for d in [0,4,8,12,15]:
    print('depth', d, 'nodes', len({i%(1<<d) for i in addresses}))
print('audit groups', [sum(a <= i%256 < a+64 for i in addresses) for a in range(0,256,64)])
print('max 4 residues', max(sum(a <= i%256 < a+4 for i in addresses) for a in range(0,256,4)))
print('mask sha256', hashlib.sha256(sum(1<<i for i in addresses).to_bytes(4096,'little')).hexdigest())
