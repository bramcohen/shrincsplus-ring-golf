"""Guard-only support with k same-site helpers and q-k uniform off-site helpers."""
from decide import specs,guard
from guard_opt import model,choices
from collections import Counter
from fractions import Fraction as F
from math import comb
W=2049
def calculate():
 _,(g,w)=specs('Uniform12')
 model.update(W=W,private=False,cap2=g[1],words=[p for p,n in zip(choices(*g),w)for i in range(n)])
 raw=[(mask,v)for mask,v in model['events']('merged',True).items() if v]
 flat=(1<<1020)-1
 def key(mask):return 1020-(mask&flat).bit_count(),1020*(W-1)-(mask>>1020).bit_count()
 co=[Counter(),Counter()]
 for i,(x,v) in enumerate(raw):
  co[0][key(x)]+=v
  for j in range(i+1):
   y,u=raw[j];co[1][key(x|y)]+=v*u*(1 if i==j else 2)
 ref=guard(g,w)
 store={}
 for m,c in enumerate(co,1):
  for k in range(1,29):
   assert sum(n*a**k for (a,b),n in c.items())==ref[m][k]
  for q in (12,19,22,28):
   vals=[F(sum(n*a**k*b**(q-k)for (a,b),n in c.items()),1020**(m+q)*(W-1)**(q-k))for k in range(q+1)]
   store[m,q]=vals
   weighted=[v*comb(q,k)*(W-1)**(q-k)for k,v in enumerate(vals)]
   print(m,q,*[float(x)for x in (vals[0],vals[1],vals[1]/F(ref[m][1],1020**(m+1)),vals[2]/F(ref[m][2],1020**(m+2)),weighted[0]/sum(weighted))])
 with open('neighbor_laws.txt','w') as fd:
  for q in (12,19,22,28):
   for k in range(q+1):print(q,k,float(store[1,q][k]),float(store[2,q][k]),file=fd)
if __name__=='__main__':
 print('moment load zeroLive oneLive oneLiveMultiplier twoLiveMultiplier zeroShareRandomStarts')
 calculate()
