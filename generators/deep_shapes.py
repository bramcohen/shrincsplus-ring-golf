"""Count distinct-helper certificates for the first digit requiring depth >1."""
from functools import cache
from math import comb
from collections import defaultdict
W=2049
K=27
B=224
MASK=(1<<((K+1)*B))-1
@cache
def total(q,t):
 if t==45:return 2*q
 n=total(q,t+1)+q
 # Sum the t to t+h implications over all starts in K_t, h up to 11.
 # Each endpoint has 2^i predecessors, at most one path from each origin.
 while True:
  old=n
  for h in range(1,min(11,45-t)+1):
   cost=sum(q*min(n,2**i)*2**(h-i) for i in range(1,h+1))
   n=min(n,(cost+min(n,2**h)*total(q,t+h))>>h)
  if old==n:return n
@cache
def cap(q,t,w):
 # Maximum number of fully reconstructed sites in a consecutive window.
 assert 1<=w<=W and t<=45
 if t==45:return min(w,q*((2*w+W-1)//W))
 v=min(w,total(q,t))
 if w*2<=W:v=min(v,(q+cap(q,t+1,w*2))//2)
 return v
def gap(q,t):
 for w in range(1,1025):
  if cap(q,t,w)<w:return w-1
 raise AssertionError
def geometry(u,q,t):
 H=min(46-t,10)
 return H,False,max(0,11-(u.bit_length()-1)-t),0 if t+H==46 else gap(q,t+H)
@cache
def marks(H,guard,minage):
 assert not guard
 N=2**H
 items=[]
 for j in range(minage,H):
  unit=N>>(j+1)
  for x in range(2**j+1):
   items.append((max(0,(2*x-1)*unit),min(N,(2*x+1)*unit),j,x))
 assert len({e[:2]for e in items})==len(items)
 return N,sorted(items)
@cache
def profile(H,guard,minage,L):
 N,A=marks(H,guard,minage)
 assert 2*L<N and comb(len(A),min(len(A)//2,K)).bit_length()<B
 by=defaultdict(dict)
 for a,b,_,_ in A:
  if a<=L:by[b][0]=by[b].get(0,0)+(1<<B)
 total=0
 for r in sorted({b for a,b,*_ in A}):
  row=by.pop(r,{})
  if not row:continue
  prev=iter(sorted(row.items()))
  l,v=next(prev,(N,0));z=0
  for a,b,_,_ in A:
   if a>r+L:break
   if b<=r:continue
   while l+L<a:
    z+=v
    l,v=next(prev,(N,0))
   if z:by[b][r]=by[b].get(r,0)+((z<<B)&MASK)
  if r+L>=N:
   while l+L<N:
    z+=v
    l,v=next(prev,(N,0))
   total+=z
 # Exclude the pair of depth-zero alternates.
 if minage==0:total-=1<<(2*B)
 assert total>=0
 return tuple((total>>(B*k))%2**B for k in range(K+1))
if __name__=='__main__':
 import csv,sys
 w=csv.writer(sys.stdout,lineterminator='\n')
 w.writerow(['width','load','layer','height','guard','minage','gap']+list(range(28)))
 for u in [16,32]:
  for q in range(10 if u==16 else 15,23 if u==16 else 28):
   for t in range(1,45):
    g=geometry(u,q,t)
    c=profile(*g)
    assert not c[0] and not c[1] and not c[2],(u,q,t,c[:5])
    w.writerow([u,q,t,*map(int,g),*c])
