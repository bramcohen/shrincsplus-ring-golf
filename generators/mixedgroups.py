"""Search for groups using common-drop and all-36 averaged tests."""
from fullswap import *
import numpy as np
base=[powers('MMMM',[255]*4,m) for m in range(1,5)]
def contribution(k):return 4*(k[0]+1)+k[1]
def data():
 rows=[];tests=[];poly=[]
 for seq in product(keys,repeat=3):
  if seq[0]>seq[2]:continue
  n=sum(map(contribution,seq))
  gains=[];z=[]
  for m,x in enumerate(base,1):
   y=powers(seq,R,m)
   gains.extend(-log2(a/b)for a,b in zip(y[:-1],x[:-1]))
   z.append(y)
  rows.append((seq,n));tests.append(gains);poly.append(z)
 return rows,np.array(tests),poly
def dual(A):
 # Find a convex combination of necessary tests with negative gain at every row.
 scale=np.maximum(np.max(abs(A),axis=0),1e-10)
 B=A/scale
 g=B.mean(axis=0)
 for t in range(12000):
  j=g.argmin()
  if g[j]>0:return None
  if t==0:weights=np.zeros(len(g))
  weights[j]+=1
  f=B@weights
  if max(f)<0:
   w=weights/scale
   return w/w.sum()
  g+=(B[f.argmax()]-g)*2/(t+3)
 return None
def cert(A):
 w=dual(A)
 if w is None:return
 out={i:float(x)for i,x in enumerate(w)if x>0}
 print('certificate',out, max(A@w),flush=True)
 return out
def test():
 rows,U,poly=data()
 n=np.array([x[1] for x in rows])
 # budget 2259 − (2240 − 408) = 427.
 extra=(427-3*n)[:,None]
 score=np.concatenate([U,extra],axis=1)
 print('rows',len(rows),flush=True)
 cert(score)
 xyz=[]
 for m in range(4):
  for e in range(-12,13):
   p=[2.**(e*j)for j in range(13)]
   z=sum(x*y for x,y in zip(p,base[m]))
   xyz.append([-log2(sum(x*y for x,y in zip(p,d[m]))/z)for d in poly])
 A=np.column_stack(xyz+[extra])
 cert(A)
if __name__=='__main__':test()
