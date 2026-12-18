"""Two targets share the middle directions, then choose independent suffixes.
One aligned and one mobile helper. Additional iid helpers enter at the guard.
"""
from flare_joint import *
import numpy as np

@cache
def squared(key,r):
 w=np.array(words(key))
 wt=np.diff(np.arange(len(w)+1)*r//len(w))
 d=caps[key][0]
 grid=np.zeros([d+1]*4,dtype=np.int64)
 grid[tuple(w.T)]=wt
 for i in range(4):grid=np.cumsum(grid,axis=i)
 masks=set((x,y) for row in transition(4) for (_,x,y),n in row)
 p={}
 for x,y in masks:
  def limit(i):
   if (x>>i)&1:return d
   a=w[:,i,None]
   return np.maximum(a,a.T) if (y>>i)&1 else a
  n=grid[tuple(limit(i)for i in range(4))]
  p[x,y]=int(((n*n)*wt[:,None]*wt[None,:]).sum())
  assert int((n*wt[:,None]*wt[None,:]).sum())==priceTable(key,r)[x,y]
 return p

# Sum over pairs of target events by inclusion-exclusion. For the mobile
# helper retain all seven non-silent offsets, indexed by 4*delta.
@cache
def table(k,g):
 model.update(W=2049,private=k==1,words=orig if g[-1]==-1 else labels(*g),cap2=g[1])
 raw=[(m,c)for m,c in model['events']('flare' if k==2 else 'merged',True).items() if c]
 mask=(1<<1020)-1
 terms=[([m>>(1020*i)&mask for i in range(7)],c) for m,c in raw]
 acc={}
 for j,(x,a) in enumerate(terms):
  for l in range(j+1):
   y,b=terms[l]
   z=[(u|v).bit_count() for u,v in zip(x,y)]
   t=sum(z)
   m=a*b*(1 if l==j else 2)*(1020-z[0])
   if not m:continue
   row=acc.setdefault(t,[0]*8)
   row[7]+=m*1020
   for i,n in enumerate(z):row[i]+=m*(1020-n)
 print('table',k,len(acc),flush=True)
 return acc
def calc(k,q,g,seq):
 w=2049
 assert w%2 and w>1024 and q>=2
 acc=table(k,g)
 n=w*1020
 vals=[sum(v[i]*(n-t)**(q-2) for t,v in acc.items()) for i in range(8)]
 assert min(vals)>0
 v=[vals[j] if j<=3 else vals[7+j-w] if j>=w-3 else vals[7] for j in (4*d%w for d in range(w))]
 local=F(sum(v),w*n**(q-2)*1020**4)
 tr=transition(4)
 for key,r in reversed(list(zip(seq,R*3))):
  p=squared(key,r)
  v=[sum(m*p[x,y]*v[d]for (d,x,y),m in row)for row in tr]
 return local,F(sum(v),w*n**(q-2)),F(v[0],n**(q-2)),F(max(v),n**(q-2))
def main():
 print('middle private guard q localRatio uniformBits sameBits worstAbsoluteBits',flush=True)
 refs={}
 old=(9,12,19,-1)
 for k,g,seq in [(0,old,aac),(1,old,aac),(1,old,((7,13),(7,12),(7,13))*3),(1,(9,9,10,15),aac),(1,(12,9,9,15),aac),(2,old,aac),(2,(5,4,5,7),aac),(2,(9,9,10,15),aac),(2,(9,10,12,15),aac)]:
  for q in (2,10,20,27):
   v=calc(k,q,g,seq)
   oldvals=refs.setdefault(q,v)
   print('AAC' if seq==aac else '6cuts',k,g,q,round(float(v[0]/oldvals[0]),6),*[round(log2(a/b),6)for a,b in zip(oldvals[1:],v[1:])],flush=True)
if __name__=='__main__':main()
