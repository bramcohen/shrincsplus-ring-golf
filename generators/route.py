"""Exact integer inclusion-exclusion for a restricted common-path experiment."""
from compare import *
from itertools import combinations
@cache
def masks(k,r,m):
 W=words(k)
 wt=weights if k=='M' else [(i+1)*r//len(W)-i*r//len(W) for i in range(len(W))]
 assert sum(wt)==r
 d=len(W[0])
 # Count the helpers missing every demand in a coordinate subset.
 lookup={}
 for mask in range(1<<d):
  ids=[i for i in range(d) if mask>>i&1]
  for t in W:
   key=mask,tuple(t[i] for i in ids)
   if key not in lookup:
    lookup[key]=sum(n for w,n in zip(W,wt) if all(w[i]<t[i] for i in ids))
 # coeff[j] is averaged over all ways to drop j constraints.
 coeff=[0]*(1<<d)
 for t,n in zip(W,wt):
  for mask in range(1<<d):
   sub=mask
   while True:
    key=sub,tuple(x for i,x in enumerate(t) if sub>>i&1)
    coeff[mask]+=n*(-1)**sub.bit_count()*lookup[key]**m
    if not sub:break
    sub=(sub-1)&mask
 a=[F(v,r**(m+1)) for v in coeff]
 assert a[0]==1 and (m!=1 or a[-1]==collision(k,r))
 return a
@cache
def joint(k,r,m):
 d=len(caps[k])
 a=[F(0)]*(d+1)
 for mask,p in enumerate(masks(k,r,m)):a[d-mask.bit_count()]+=p
 return a
def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def ratios(n,e,ranks,m):
 a=b=[F(1)]
 for _ in range(4*n):b=mul(b,joint('M',255,m))
 for k,r in zip('E'*e+'S'*(3*n-e),ranks):a=mul(a,joint(k,r,m))
 assert len(a)==len(b)==12*n+1
 return [-log2(x/y) for x,y in zip(a,b)]
if __name__=='__main__':
 import json
 out=[]
 for n,e,s,v,c,ok,b,fs,r in records():
  values=[ratios(n,e,r,m) for m in [1,2,3,4]]
  assert abs(values[0][0]-b)<1e-9
  out.append(dict(groups=n,E=e,S=s,verify=v,reserve=c,passCost=ok,build=fs,ranks=r,gain=values))
  print(n,e,v,c,*[round(x[0],4) for x in values],*[round(min(x),4) for x in values],flush=True)
 Path(__file__).with_name('route.json').write_text(json.dumps(out,indent=1)+'\n')
