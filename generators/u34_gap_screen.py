"""Charge the unresolved part of a sibling reconstruction after eleven steps."""
from pathlib import Path
from functools import cache
from math import comb,perm
import os,sys,subprocess
import deep_shapes
os.chdir(Path(__file__).resolve().parent)
W=2049
rows=[list(map(float,v.split()))for v in open("deep_prefix.txt")]
def cost(q,k):
 return sum(comb(k,j)*perm(min(q,4),j)*perm(max(q-4,0),k-j)*4**j for j in range(min(4,k)+1))/1024**k
def pref(t):
 return [sum(v[4+t]*cost(int(v[1]),k)for v in rows) for k in range(29)]
def factor(t,r):return max(x/r**k for k,x in enumerate(pref(t)))
@cache
def residual(N,J,g):
 from collections import defaultdict
 B=256;mask=(1<<(29*B))-1
 assert comb(2*N+J,28)<2**B and g*2<N
 A=[]
 for j in range(J):
  u=1<<(J-j-1)
  for x in range((N>>(J-j))+1):
   A.append((max(0,(2*x-1)*u),min(N,(2*x+1)*u)))
 A.sort()
 by=defaultdict(dict)
 for a,b in A:
  if a<=g:by[b][0]=by[b].get(0,0)+(1<<B)
 total=0
 for r in sorted({b for a,b in A}):
  row=by.pop(r,{})
  prev=iter(sorted(row.items()))
  l,v=next(prev,(N,0));z=0
  for a,b in A:
   if a>r+g:break
   if b<=r:continue
   while l+g<a:
    z+=v
    l,v=next(prev,(N,0))
   if z:by[b][r]=by[b].get(r,0)+((z<<B)&mask)
  if r+g>=N:
   while l+g<N:
    z+=v
    l,v=next(prev,(N,0))
   total+=z
 return tuple((total>>(B*k))%2**B for k in range(29))
def coeff(L,extra=33):
 J=min(extra,10-(L.bit_length()-1)-(L&(L-1)!=0))
 N=L<<J
 assert N<=1024
 g=0 if J==extra else 36
 return residual(N,J,g)
if __name__=='__main__':
 for L in range(1,37):
  a=coeff(L); print(L,next((i for i,n in enumerate(a)if n),-1),sum(v*.018**k for k,v in enumerate(a)),a[:6])
