#!/usr/bin/env python3
"""Word tables for cuts 32 and 28 with the rank words merged into groups.

    group_words.py SRC_DIR RANK_BINARY OUT_DIR DIV

Words whose digits agree after integer division by DIV form a group; the group keeps the total
mass and the entrywise maximum of its members' comparison laws. Every entry of the word table
is a polynomial with nonnegative coefficients in those laws, so the merged table dominates the
exact one. Writes OUT_DIR/W32 and OUT_DIR/W28 for fold_pilot.py. SRC_DIR holds UniformSum.json.
"""
import sys,json,subprocess,math
from fractions import Fraction as F
from itertools import product
from pathlib import Path
src,rank,out,div=Path(sys.argv[1]),sys.argv[2],Path(sys.argv[3]),int(sys.argv[4])
def up(x):
    z=float(x)
    return z if z>=x else math.nextafter(z,math.inf)
dd=json.loads((src/'UniformSum.json').read_text())
for b,(c,t,r) in ((28,dd['middle'][5]),(32,dd['middle'][6])):
    words=[v for v in product(range(c+1),repeat=4) if sum(v)==t];n=len(words)
    w=[(i+1)*r//n-i*r//n for i in range(n)];groups={}
    for a,v in zip(words,w):
        x=[0]*16
        for cc,f in zip(words,w):x[sum((p>q)<<j for j,(p,q)in enumerate(zip(a,cc)))]+=f
        g=groups.setdefault(tuple(d//div for d in a),[0,[0]*16])
        g[0]+=v;g[1]=[max(p,q) for p,q in zip(g[1],x)]
    infl=max(F(sum(g[1]),r) for g in groups.values())
    mean=sum(F(g[0],r)*F(sum(g[1]),r) for g in groups.values())
    data=[str(len(groups))]+[' '.join(up(F(y,r)).hex()for y in (g[0],*g[1])) for g in groups.values()]
    with (out/f'W{b}').open('wb')as f:subprocess.run([rank],input=('\n'.join(data)+'\n').encode(),stdout=f,check=True)
    print('cut',b,'words',n,'groups',len(groups),'law mass: mean',float(mean),'max',float(infl),flush=True)
