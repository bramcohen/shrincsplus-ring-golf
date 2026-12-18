"""Uniform12 direct coverage. Generate signed integer block and terminal tables."""
from decide import specs
from neighbor_support import model,choices,Counter
import numpy as np,itertools,sys,re
from pathlib import Path
from fractions import Fraction
from functools import cache
def signed(spec,start,boost):
 c,t,w=spec;r=sum(w)
 ws=np.array([v for v in itertools.product(*(range(x+1)for x in c))if sum(v)==t])
 f=np.zeros(tuple(x+1 for x in c),np.int64);f[tuple(ws.T)]=w
 for i in range(4):f=f.cumsum(axis=i)
 # threshold -1 is unrestricted, zero requires an absent input
 shape=tuple(x+2 for x in c)
 Q=np.indices(shape,dtype=np.int64).reshape(4,-1).T
 for j in range(4):Q[Q[:,j]==c[j]+1,j]=-1
 size=len(Q);v=np.zeros((size,4),dtype=np.int64)
 # Each term of the single helper polynomial is either a send along
 # a consecutive run of coordinates, or a visit at its departure.
 def test(i,j):
  idx=tuple(np.where(Q[:,k]<=0,c[k],Q[:,k]-1) if i<=k<j else c[k]for k in range(4))
  return f[idx]*np.all(Q[:,i:j]!=0,axis=1)
 def live(i):
  return sum((Q[:,j]<0)*test(i,j)*2**(3-j+i) for j in range(i,4)),test(i,4)
 v[:,0],v[:,1]=live(0)
 for j in range(start,4):
  a,b=live(j+1)
  v[:,2]+=16*((Q[:,j]<0)*r+boost*test(j,j+1))+a*2**(j+1)
  v[:,3]+=b*2**(j+1)
 coeff=[]
 for m in (1,2):
  z=f**m
  for i in range(4):z=-np.diff(z,axis=i,prepend=0,append=0)
  coeff.append(z.ravel())
 # -diff array index 0 is threshold 0, last index is unrestricted
 ans=Counter()
 for vec,a,b in zip(v,*coeff):
  key=tuple(map(int,vec))
  if a or b:
   x,y=ans.get(key,(0,0));ans[key]=x+int(a),y+int(b)
 assert sum(x for x,y in ans.values())==0
 return [(a,b,*v)for v,(a,b)in ans.items() if a or b]
def run():
 seq,h=specs('Uniform12')
 for i,start in [(0,4),(1,3),(1,2),(1,1),(2,0),(8,0)]:
  spec=seq[i];r=sum(spec[2]);terms=signed(spec,start,2)
  print(len(terms),r)
  for t in terms:print(*t)
 g,w=h
 model.update(W=2049,private=False,cap2=g[1],words=[p for p,n in zip(choices(*g),w)for i in range(n)])
 raw=[(mask,v)for mask,v in model['events']('merged',True).items()if v]
 flat=(1<<1020)-1
 def key(x):
  z=(x&flat).bit_count()
  return z,x.bit_count()-z
 a,b=Counter(),Counter()
 for i,(x,v)in enumerate(raw):
  a[key(x)]+=v
  for j in range(i+1):
   y,u=raw[j];b[key(x|y)]+=v*u*(1 if i==j else 2)
 keys=set(a)|set(b);print(len(keys))
 for k in sorted(keys):print(*k,a[k],b[k])
 scales={}
 for path in ['rootmoment/inactive_scale.txt','rootflowcert/scale.txt']:
  for i,n,num,den in re.findall(r'\((\d+), (\d+),\s*(\d+)\s*/\s*(\d+)\)',Path('../'+path).read_text()):
   scales[int(i),int(n)]=Fraction(int(num),int(den))
 assert len(scales)==84
 for (i,n),x in sorted(scales.items()):print(i,n,float(x))
if __name__=='__main__':run()
