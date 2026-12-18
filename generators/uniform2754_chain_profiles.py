"""Emit integer threshold profiles. Columns are follower and fresh exit counts by duration."""
import numpy as np, re,sys
from pathlib import Path
raw=Path('Alias29Alphabet.lean').read_text()
def generate(name,N,start,h,cut):
    rates=[(1,1,1,1),(2,1,1,1),(0,2,1,1),(0,0,2,1),(0,0,0,2),(0,0,4,0),(0,0,0,4),(2,2,2,1)][cut]
    word=int(re.search('def '+name+r' : Nat := 0x([0-9a-fA-F]+)',raw)[1],16)
    a=np.array([[(word>>(4*i+16*j))&15 for i in range(4)] for j in range(N)])
    caps=a.max(axis=0)
    f=np.zeros(tuple(caps+1),dtype=np.int64)
    np.add.at(f,tuple(a.T),1)
    for j in range(4):f=f.cumsum(axis=j)
    X=np.indices(tuple(caps+2)).reshape(4,-1).T
    un=X==caps+1
    def test(l,r):
        return f[tuple(np.where(X[:,i]==0,caps[i],X[:,i]-1) if l<=i<r else np.full(len(X),caps[i]) for i in range(4))]*np.all(X[:,l:r]!=0,axis=1)
    weights=[]
    for d in range(12):
        w=np.maximum(0,np.minimum(4096*f-(2048*N>>d),(4096*N>>d)-2048*f))
        for j in range(4):w=-np.diff(w,axis=j,prepend=0,append=0)
        weights.append(w.ravel())
    keep=np.any(weights,axis=0)
    for mask in range(0,16,2):
        z=np.zeros((len(X),9),dtype=np.int64)
        for l in range(5):
            if l and l<=start:continue
            for j in range(l,5):
                if any(mask>>b&1 for b in range(l,j+1)):continue
                col=(3 if l else 0)+(2 if j==4 else 1 if j==0 else 0)
                m=(1<<l if j==4 else 8<<l>>j)//(2 if l else 1)
                v=m*test(l,j)*(un[:,j] if j<4 else 1)
                z[:,col]+=v
                if l:z[:,col+3]+=v*rates[l-1]
        for i in range(start,4):
            z[:,3+(i==0)]+=8*N*un[:,i]
            z[:,3+(i<2)]+=8*test(i,i+1)
            if rates[i]:
                z[:,6+(i==0)]+=8*N*un[:,i]*rates[i]
                z[:,6+(i<2)]+=8*test(i,i+1)*rates[i]
        print(h,N,mask,int(keep.sum()))
        np.savetxt(sys.stdout,np.column_stack([z,*weights])[keep],fmt='%d')
for h,(name,N,s) in enumerate([('top',255,4),('second',255,3),('second',255,2),('second',255,1),('middle',1445,0),('last',2025,0)]):
    for cut in ([0] if h<4 else range(8)):generate(name,N,s,h*8+cut,cut)
