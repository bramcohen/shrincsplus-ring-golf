"""Eleven generations with up to two repeated labels. Integer coefficients."""
from deep_shapes import K,marks,gap,geometry,profile
from functools import cache
from collections import defaultdict
from math import comb
B=300
MASK=(1<<((K+1)*B))-1
def alias(x):
 d=min(x,1024-x)
 return 0 if d>=512 else 1024>>(1+d.bit_length())
@cache
def table(minage,L):
 N,A=marks(11,False,minage)
 assert comb(len(A),K+2).bit_length()+2*10+2*(K+2).bit_length()<B
 # coefficients indexed by 0,1,2 reused labels, packed by number of fresh labels
 by=defaultdict(dict)
 for a,b,j,x in A:
  if a<=L:
   s=by[b].setdefault(0,[0,0,0])
   s[0]+=1<<B
   if j==10:s[1]+=alias(x)
 total=[0,0,0]
 for r in sorted({b for a,b,*_ in A}):
  row=by.pop(r,{})
  if not row:continue
  prev=iter(sorted(row.items()))
  l,v=next(prev,(N,None));z=[0,0,0]
  for a,b,j,x in A:
   if a>r+L:break
   if b<=r:continue
   while l+L<a:
    for i in range(3):z[i]+=v[i]
    l,v=next(prev,(N,None))
   if any(z):
    s=by[b].setdefault(r,[0,0,0])
    e=alias(x) if j==10 else 0
    for i in range(3):
     s[i]+=((z[i]<<B)&MASK)+(e*z[i-1] if i else 0)
  if r+L>=N:
   while l+L<N:
    for i in range(3):z[i]+=v[i]
    l,v=next(prev,(N,None))
   for i in range(3):total[i]+=z[i]
 if not minage:total[0]-=1<<(2*B)
 assert all(v>=0 for v in total)
 rows=tuple(tuple((v>>(B*k))%2**B for k in range(K+1)) for v in total)
 assert rows[0]==profile(11,False,minage,L)
 return rows
def shapes(u,q,t):
 if t<=35:
  j=max(0,11-(u.bit_length()-1)-t)
  l=gap(q,t+11) if t<35 else 0
  return table(j,l)
 return profile(*geometry(u,q,t)),(0,)*28,(0,)*28
if __name__=='__main__':
 import csv,sys
 w=csv.writer(sys.stdout,lineterminator='\n')
 w.writerow(['width','load','layer','aliases']+list(range(28)))
 for u in [16,32]:
  for q in range(10 if u==16 else 15,23 if u==16 else 28):
   for t in range(1,45):
    for i,c in enumerate(shapes(u,q,t)):
     w.writerow([u,q,t,i,*c])
