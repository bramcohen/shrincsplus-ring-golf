"""Build unrestricted and no-adjacent-activation rank masks, then full guard."""
from pathlib import Path
import sys,struct,subprocess,tempfile,resource,os,math,csv,time
import numpy as np
from multi_deep_split import masks, ordinary
from decide import specs
N=79
def stats(msg):
 print(msg,'peak MiB',*(round(resource.getrusage(w).ru_maxrss/(1024**2),2)for w in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)),flush=True)
def atoms(b,f):
 c,d,X,Y,p,_,_=masks(b)
 r=sum(specs('Uniform12')[0][b//4][2])
 # Quantize the exact integer numerators back to their known denominators.
 def norm(v,u):
  a=v*u
  assert np.max(np.abs(np.rint(a)-a))<1e-7
  return np.rint(a)/u
 for avoid in range(8):
  keep=[0]+[i for i in (1,2,3)if not (avoid>>(i-1)&1)]
  A=np.stack([c,d,X[keep].sum(0)-c,Y[keep].sum(0)-d],axis=1)
  W=p.copy()
  if avoid:W[:,np.arange(16)%8!=avoid]=0
  z=np.concatenate([norm(A,16*r),norm(W,r)],axis=1)[np.any(W!=0,axis=1)]
  assert z.shape[1]==20 and z[:,:4].min()>=0
  f.write(struct.pack('<ii',int(avoid!=0),len(z)))
  f.write(z.astype('<f8').tobytes())
def run(b,d):
 out=Path(f'pack_rank_{b}.bin')
 with tempfile.TemporaryFile()as f, (d/'data').open('wb')as g:
  atoms(b,f);f.seek(0)
  subprocess.run([d/'rank'],stdin=f,stdout=g,check=True)
 W=np.memmap(d/'data',dtype='<f8',shape=(2,16,N,N,N),mode='r')
 old=ordinary(b,True)
 z=W[:,:,:29,:29,:29].sum(0)
 for k in range(29):
  assert np.allclose(z[:,k,:29-k],old[:,k,:29-k],rtol=1e-9,atol=1e-13)
 os.replace(d/'data',out)
 stats('validated '+str(out))
 return W
if __name__=='__main__':
 with tempfile.TemporaryDirectory(dir='.')as t:
  d=Path(t)
  subprocess.run(['clang++','-std=c++17','-O3','-mcpu=native','pack_rank.cpp','-o',str(d/'rank')],check=True)
  for b in map(int,sys.argv[1:]):run(b,d)
