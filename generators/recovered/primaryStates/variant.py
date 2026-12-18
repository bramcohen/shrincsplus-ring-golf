"""Estimate the finiteOpen envelope separately by date. Inputs are model estimates."""
import math,sys
from fractions import Fraction as F
from pathlib import Path
from unified_small import g
from Uniform2754ChainRimPostLagLateDirect import weight
root,work=map(Path,sys.argv[1:])
totals={}
for j in (32,33):
  masses={q:[0.]*29 for q in range(3,29)}
  for q,V in masses.items():
    for u in (16,32,64):
      data=(root/'prefix'/f'unpruned_{u}_{q}').read_text().splitlines()
      matches=[s.split() for s in data if int(s.split()[2])==j+1]
      assert len(matches)==1
      a,b,t,*vals=matches[0]
      assert (int(a),int(b),len(vals))==(u,q,q+1)
      z=float(weight(u,q))*2*min(1,2*q/2048)
      for d,v in enumerate(vals):V[d]+=z*float(F(v))*g(u,j+1)**d
  for cutoff in (7,):
    with (work/f'full{j}_{cutoff}').open('w') as out:
      for l in range(1,29):
        V=[math.fsum(masses[q][i] for q in range(cutoff,29)) for i in range(29)]
        if l==1:
          with (work/f'mom{j}').open('w') as moment:
            print(*V,file=moment)
        shifted=[math.fsum(V[d+r]*math.comb(3*l+2,r)*4**r for r in range(min(28-d,3*l+2)+1))/5**(l+1) for d in range(29)]
        print(l,*shifted,file=out)
