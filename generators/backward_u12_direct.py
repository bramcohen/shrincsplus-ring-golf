"""Last eight ordinary tests with a necessary outer-half cover on every missed digit."""
from backward_u12 import *
from decide import specs
from math import factorial
import numpy as np
R=np.longdouble
def half(r):
    # The small half is itself a full cone rooted at r+1.
    p=list(unpack(count((r+1,)))) if r<44 else [0,0,1]+[0]*(MAX-2)
    p[1]=1
    return p

def transfers(spec,centers=None):
    caps,total,w=spec
    ws=[v for v in product(*(range(x+1)for x in caps))if sum(v)==total]
    r=sum(w)
    f=np.zeros(tuple(x+1 for x in caps),dtype='int64')
    f[tuple(np.array(ws).T)]=w
    for i in range(4):f=f.cumsum(axis=i)
    Q=np.indices(tuple(x+2 for x in caps)).reshape(4,-1).T
    for i in range(4):Q[Q[:,i]==caps[i]+1,i]=-1
    def test(i,j):
        idx=tuple(np.where(Q[:,k]<=0,caps[k],Q[:,k]-1) if i<=k<j else caps[k] for k in range(4))
        return f[idx]*np.all(Q[:,i:j]!=0,axis=1)/R(r)
    def live(i):
        return sum((Q[:,j]<0)*test(i,j)/2**(j-i+1) for j in range(i,4)),test(i,4)/2**(4-i)
    a,b=live(0)
    x,y=np.zeros(len(Q),dtype=R),np.zeros(len(Q),dtype=R)
    for j in range(4):
        h,k=live(j+1)
        x+=((Q[:,j]<0)+test(j,j+1)+h)/2
        y+=k/2
    cs=np.zeros((len(Q),5),dtype='int64')
    for word,mass in zip(ws,w):
        for mask in range(16):
            # unrestricted coordinates contribute +1, threshold at target rank contributes rho-1
            idx=tuple(word[j] if mask>>j&1 else caps[j]+1 for j in range(4))
            ii=np.ravel_multi_index(idx,tuple(x+2 for x in caps))
            degree=mask.bit_count()
            for h in range(degree+1):cs[ii,h]+=mass*comb(degree,h)*(-1)**(degree-h)
    used=np.any(cs!=0,axis=1)
    p=cs[used].astype(R)/r
    def powers(z):
        v=z[used]
        return np.cumprod(np.stack([np.ones_like(v)]+[v]*MAX),axis=0)
    A,B,C,D,E,J=map(powers,(a+x,b+y,x+y,a+b,a,x))
    y0=b[used]
    y1=y[used]
    from gap26_path import T
    guard=R(T.numerator)/T.denominator
    # First moments in the number of helpers surviving through 44.
    B0,B1=map(powers,(b,y))
    # First block h assigned contacts, i alive at the end. Second block m new assignments.
    F=np.zeros((MAX+1,MAX+1,5),dtype=R)
    G=np.zeros_like(F);V=np.zeros_like(F)
    for h in range(MAX+1):
        for i in range(h+1):
            if centers is None:
                F[h,i]=((A[h-i]*B[i])@p)*comb(h,i)
            elif h>=centers:
                # h = total labels in block one including fixed centers.
                u=h-centers
                lo=max(0,i-u)
                hi=min(i,centers)
                for d in range(lo,hi+1):
                    F[h,i]+=((E[centers-d]*B0[d]*J[u-i+d]*B1[i-d])@p)*comb(centers,d)*comb(u,i-d)
        for i in range(MAX+1-h):
            G[h,i]=(C[h]*D[i])@p
            if h:V[h,i]+=((C[h-1]*D[i]*y1)@p)*h
            if i:V[h,i]+=((C[h]*D[i-1]*y0)@p)*i
    assert np.allclose(G[0,0],[0,0,0,0,1])
    F[0,0]=G[0,0]=[0,0,0,0,1]
    if centers:F[0,0]=0
    out=np.zeros((MAX+1,9),dtype=R)
    weighted=np.zeros_like(out)
    k=centers or 0
    for n in range(k,MAX+1):
        for h in range(k,n+1):
            z=F[h,:h+1].T@G[n-h,:h+1]
            v=F[h,:h+1].T@V[n-h,:h+1]
            factor=R(comb(n-k,h-k))/factorial(n-k)
            for i in range(5):
                out[n-k,i:i+5]+=z[i]*factor
                weighted[n-k,i:i+5]+=v[i]*factor
        assert np.isclose(out[n-k].sum(),R(13 if centers is None else 12)**(n-k)/factorial(n-k),rtol=1e-10)
    # A central survivor supplies T at rate guard/4. Other T helpers
    # first contact at layer 44 or 45 and supply it at 3*guard/4.
    weighted[1:]+=3*out[:-1]
    return out,weighted*guard/4

def populate(centers=None):
    seq,_=specs('Uniform12')
    assert seq[9]==seq[10]
    both=transfers(seq[9],centers)
    rho=np.max([half(r)for r in range(37,45)],axis=0).astype(R)
    for f in both:
        emit=np.zeros((MAX+1,9),dtype=R)
        for d in range(9):
            emit[:,d]=np.convolve(f[:,d],np.polynomial.polynomial.polypow(rho,d))[:MAX+1]
        assert np.min(emit)>-1e-16
        yield emit

if __name__=='__main__':
    em,g=populate()
    for name,z in [('direct',em),('guard',g)]:
        with open(f'backward_u12_{name}.csv','w')as f:
            w=csv.writer(f)
            w.writerow(['h','total',*range(9)])
            for i,row in enumerate(z):w.writerow([i,row.sum(),*row])
        for q in (12,16,22,28):
            rates=np.array([R(perm(q,h))/R(2048)**h for h in range(MAX+1)])
            out=rates@z
            print(name,q,out.sum(),out[0])
    e=np.zeros_like(em)
    check=np.zeros_like(g)
    with open('backward_u12_centers.csv','w')as f:
        w=csv.writer(f)
        w.writerow(['centers','h','ordinary','with_T','direct_with_T'])
        for k in range(MAX+1):
            a,b=populate(k)
            for i in range(MAX+1-k):
                w.writerow([k,i,a[i].sum(),b[i].sum(),b[i,0]])
                e[k+i]+=a[i]/factorial(k)
                check[k+i]+=b[i]/factorial(k)
    assert np.allclose(e,em,rtol=1e-9,atol=1e-18)
    assert np.allclose(check,g,rtol=1e-9,atol=1e-18)
