"""Joint upper moments at the 11-step cut for a complete first cover."""
from functools import cache
from cohort_price import C, price, prefix, ds
from math import comb, fsum
N=2048
W=N+1
@cache
def transitions(l,r):
    return [(a,b,j,x) for a,b,j,x in ds.marks(11,False,0)[1] if l<a<=r and r<b]
@cache
def count(l,r,n):
    if r==N or n==0:return int(r==N and n==0)
    return sum(count(r,b,n-1) for a,b,j,x in transitions(l,r))
def shapes(n,l=-1,r=0):
    if n==0:
        if r==N:yield ()
        return
    for a,b,j,x in transitions(l,r):
        if count(r,b,n-1):
            u=N>>(j+1)
            for rest in shapes(n-1,r,b):
                yield (((2*x-1)*u,(2*x+1)*u),)+rest
import numpy as np
def occupancy(batch,sites):
    # Integrate over y=target_11 in {-1,0,...,2046} by intervals of constancy.
    m=batch.shape[1];runs=len(batch)
    intervals=batch[:,:,None,:]-np.array(sites)[None,None,:,None]+1
    shifted=intervals%W
    dim=(runs,-1)
    edges=shifted.reshape(dim)
    order=edges.argsort(axis=1)
    bounds=np.concatenate((np.zeros((runs,1),dtype=int),np.take_along_axis(edges,order,axis=1),np.full((runs,1),N,dtype=int)),axis=1)
    size=np.diff(bounds,axis=1)
    assert np.all(size>=0)
    lengths=batch[:,:,1]-batch[:,:,0]
    assert np.all(lengths>0) and np.all(lengths<=N)
    p=np.zeros((runs,size.shape[1],m+1),dtype=np.float64)
    p[:,:,0]=1
    for j in range(m):
        current=shifted[:,j]
        starts=current[:,:,0];ends=current[:,:,1]
        # Each active interval contributes one possible helper position.
        active=np.sum(starts>ends,axis=1)
        index=(order//(len(sites)*2)==j)
        change=index.astype(int)*(1-2*(order%2))
        h=np.concatenate((active[:,None],active[:,None]+np.cumsum(change,axis=1)),axis=1)
        v=h/lengths[:,j,None]
        v[size==0]=0
        assert np.all(v>=0) and np.all(v<=1)
        old=p[:,:,:j+1].copy()
        p[:,:,:j+1]*=(1-v[:,:,None])
        p[:,:,1:j+2]+=old*v[:,:,None]
    return np.einsum('rt,rtk->k',size,p)/N

def distribution(m,sites):
    assert len(set(z%W for z in sites))==len(sites)
    assert 3<=m<=11 and all(C[i][m-i]==0 for i in (1,2))
    n=count(-1,0,m)
    assert n==C[0][m]
    arrays=np.array(list(shapes(m)))
    assert arrays.shape==(n,m,2)
    v=sum(occupancy(arrays[i:i+1000],sites) for i in range(0,n,1000))/n
    assert abs(v.sum()-1)<1e-9 and v.min()>=0
    return v
def envelope(dist,q,d):
    n=q-(len(dist)-1)
    assert n>=0
    x=d/N
    return np.convolve(dist,[comb(n,k)*x**k*(1-x)**(n-k)for k in range(n+1)])
def moments(law):
    return np.array([fsum(comb(j,k)*p for j,p in enumerate(law) if j>=k)for k in range(len(law))])
def main():
    import csv
    with open('jointcover.csv','w') as f:
        out=csv.writer(f)
        out.writerow(['size','sites','q','order','upper_tail','upper_choose'])
        for m in range(3,12):
            for desc,sites in [('center',[0]),('alt',[1024]),('entry',[0,1024,1025]),('close',[-1,0,1])]:
                v=distribution(m,sites)
                if desc=='center':assert not any(v[4:])
                if m==11:print(desc,v,flush=True)
                for q in range(m,29):
                    bound=envelope(v,q,len(sites))
                    for k,x in enumerate(moments(bound)):
                        out.writerow([m,desc,q,k,fsum(bound[k:]),x])
if __name__=='__main__':main()
