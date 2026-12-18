"""One additional block with arbitrary repairs, marker depth limited to 41-r."""
from forced_block import *
import math
from deep_shapes import cap
from multi_deep_geometry import J
@cache
def load():
    src=inspect.getsource(core.transfers)
    src=src[:src.index('    x,y=np.zeros')]+"""
    X=np.zeros((4,len(Q)),dtype=R)
    Y=X.copy()
    X[0]=a
    Y[0]=b
    for j in range(4):
        h,k=live(j+1)
        X[j]+=((Q[:,j]<0)+test(j,j+1)+h)/2
        Y[j]+=k/2
"""+src[src.index('    cs=np'):src.index('    used=')]+"""
    used=cs[:,0]!=0
    return X[:,used].astype(float),Y[:,used].astype(float),cs[used,0]/float(r),Q[used].T<0
"""
    ns=dict(vars(core))
    exec(src,ns)
    fee=np.zeros((N,N))
    for row in csv.DictReader(open('backward_u12_full.csv')):
        fee[int(row['centers']),int(row['h'])]=float(row['full'])
    return (*ns['transfers'](specs('Uniform12')[0][8]),fee)

def weight(i,J,q):
    d=2.**(-1-J)
    side=.5-(cap(q,43+i,512)/1024 if i<3 else 0)
    goal=side-q*d
    assert goal>0
    out=[1.]
    for j in range(1,J+1):
        amt=2.**-j
        y=lambda z:min(1.,max(0.,z-d)/goal)
        out.append(2*y(amt/2)+((1<<(j-1))-1)*y(amt))
    return out
@cache
def matrices(q):
    X,Y,p,masks,fee=load()
    A=np.zeros((10,len(p)))
    B=A.copy();D=A.copy()
    A[:4]=X;B[:4]=Y;D[:4]=X/256
    for i in range(4):
        for j,w in enumerate(weight(i,J[i],q)):
            A[1+i+j]+=w*masks[i]
            D[1+i+j]+=w*masks[i]*2.**(j-(9 if i<3 else 8))
    return A,B,D,p,fee

def transfer(q,z,e):
    A,B,D,p,fee=matrices(q)
    price=(1+z*2.**(-np.arange(10)*e))
    a,b,d=price@A,price@B,price@D
    def powers(a):
        return np.cumprod(np.vstack([np.ones_like(a)]+[a]*MAX)/np.array([1,*range(1,N)])[:,None],axis=0)
    U,V,W=map(powers,(a,b,d))
    P=np.stack([U[n-l]*W[l] for n in range(N)for l in range(n+1)])@(V*p).T
    P[0,0]=0.
    T=np.zeros(N,dtype=P.dtype)
    for n in range(N):
        for l in range(n+1):
            y=fee[:N-n,l:l+N-n]*P[n*(n+1)//2+l,:N-n,None]
            base=y.sum(axis=0)
            for j in range(N-n):
                T[n+j]+=sum(y[k,j-k]*price[4]**(j-k)*float(perm(l+j-k,l))for k in range(j+1)if l+j-k<N)
    return T
def run(q,e):
    values=[transfer(q,np.exp(2j*math.pi*k/29),e)for k in range(15)]
    f=np.fft.fft(np.array(values+list(np.conj(values[1:][::-1]))),axis=0).real.T/29
    f[0]=0
    v=transfer(q,0,e)
    assert np.allclose(v,f[:,0],rtol=1e-6,atol=1e-20)
    f[:,0]=v
    for h in range(1,N):
        assert min(f[h])>=-1e-10*max(f[h])
        f[h,1:h+1]+=max(f[h])*1e-11
        f[h,h+1:]=0.
    for z in (16.,256.):
        v=transfer(q,z,e)
        f[:,1:]=np.minimum(f[:,1:],v[:,None]/z**np.arange(1,N))
    return f
if __name__=='__main__':
    out=csv.writer(open('multi_deep_block.csv','w'))
    for e in (.5,.75,.875):
        f=run(28,e)
        for h,v in enumerate(f):out.writerow([e,h,*v])
        print(e,fsum(v[0]*perm(28,h)/2048**h for h,v in enumerate(f)),flush=True)
