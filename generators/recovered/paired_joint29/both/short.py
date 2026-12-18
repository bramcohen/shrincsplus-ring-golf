from pathlib import Path
from math import fsum
import sys
D=Path(sys.argv[1])
w={(int(u),int(q)):float(v) for u,q,v,_ in map(str.split,(D/'rates').open())}
def run(u,lim,tiers):
 j=29
 for i in tiers:
  i=min(i,lim)
  print(u,i,fsum(w[u,q] for q in range(j,i+1)),1e-11)
  j=i+1
  if i==lim:break
run(16,68,[30,34,44,68])
run(32,72,[31,37,47,72])
run(64,73,[37,73])
