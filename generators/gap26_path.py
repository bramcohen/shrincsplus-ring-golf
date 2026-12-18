"""Deterministic suffix projection from fixed helper routes. No future ordinary or terminal rank used by a gap witness."""
from csv import DictReader,writer
from fractions import Fraction as F
from functools import cache
from itertools import product
from deep_shapes import cap
from decide import specs
from guard_opt import choices
seq,(g,w)=specs('Uniform12')
words=[p for p,n in zip(choices(*g),w)for _ in range(n)]
T=F(sum(sum((c<=z)+(c==0 and b==g[1])for _,_,c in words)for a,b,z in words),len(words)**2)
assert len(words)==255 and max(sum((c<=z)+(c==0 and b==g[1])for _,_,c in words)for a,b,z in words)==255
@cache
def send(r):
 caps,s,w=seq[(r-1)//4]
 v=[x[(r-1)%4] for x in product(*(range(y+1)for y in caps))if sum(x)==s]
 assert len(v)==len(w)
 return F(sum(i*j for a,i in zip(v,w) for b,j in zip(v,w) if a>=b),sum(w)**2)
@cache
def path(q,t):
 h=46-t
 n=1<<h
 best=(T*q*((n+2048)//2049)/n,(h,))
 for h in range(1,min(11,44-t)+1):
  n=1<<h
  r=t+h
  if (r-1)//4==(t-1)//4:continue
  prev,steps=path(q,r)
  best=min(best,((q*send(r)+cap(q,r,n))/n*prev,(h,)+steps))
 return best
def rows():
 for src in ['u34_gap_front.csv','u34_gap_reprice.csv']:
  with open(src)as f:
   for row in DictReader(f):
    yield (int(row['width']),int(row['q']),int(row['t'])),float(row['gap_uG'])
if __name__=='__main__':
 with open('u34_gap_moments.csv')as f:
  full={(int(i['width']),int(i['q']),int(i['t'])):float(i['tail_uG'])for i in DictReader(f)}
 a={}
 with open('gap26_cells.csv','w')as f:
  out=writer(f,lineterminator='\n');out.writerow(['width','q','t','steps','factor','gap_uG','H11tail_uG'])
  for (u,q,t),gap in rows():
   factor,steps=path(q,t)
   factor=float(factor)
   v=gap*factor;w=full[u,q,t]*factor
   out.writerow([u,q,t,'+'.join(map(str,steps)),factor,v,w])
   x,y=a.get(t,(0,0));a[t]=x+v,y+w
 print('T',T,float(T))
 for t in sorted(a):
  print(t,*a[t],float(path(20,t)[0]),path(20,t)[1])
