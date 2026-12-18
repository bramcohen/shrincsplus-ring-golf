"""Marked first contact transfer for 33..36, then 37..44 with guard."""
import backward_u12_direct as core
from backward_u12_direct import *
from math import perm,fsum
import inspect,csv
from functools import cache

N=29
assert MAX==N-1
@cache
def terminal():
    full=np.zeros((N,N))
    for row in csv.DictReader(open('backward_u12_full.csv')):
        full[int(row['centers']),int(row['h'])]=float(row['full'])
    tail=np.zeros((N,N,N))
    for n in range(1,N):
        for k in range(n+1):
            for f in range(N-n):
                tail[n,k,f]=fsum(perm(n-k,l)*comb(l+f,l)*full[k,l+f]/256**l for l in range(n-k+1))
    return tail

@cache
def columns():
    src=inspect.getsource(core.transfers)
    src=src[:src.index('    x,y=np.zeros')]+'''
    X=np.zeros((5,len(Q)),dtype=R)
    Y=X.copy()
    X[0]=a
    Y[0]=b
    for j in range(4):
        h,k=live(j+1)
        X[j]+=((Q[:,j]<0)+test(j,j+1)+h)/2
        Y[j]+=k/2
        X[j+1]+=Q[:,j]<0
'''+src[src.index('    cs=np'):src.index('    used=')]+'''
    used=cs[:,0]!=0
    return X[:,used].astype(float),Y[:,used].astype(float),cs[used,0]/float(r)
'''
    ns=dict(vars(core))
    exec(src,ns)
    return ns['transfers'](specs('Uniform12')[0][8])

@cache
def block(a,e):
    X,Y,p=columns()
    B=np.array([2**max(0,a-i) for i in range(5)])
    C=np.array([2**(-e*max(0,i-a)) for i in range(5)])
    def powers(X):
        A=B@X
        D=(B*C)@X
        R=np.cumprod(np.stack([np.ones_like(A)]+[A]*MAX),axis=0)
        S=np.cumprod(np.stack([np.ones_like(D)]+[D]*MAX),axis=0)
        return np.stack([R[n-i]*S[i]/float(factorial(n-i)*factorial(i)) for n in range(N) for i in range(n+1)])
    U,V=powers(X),powers(Y)
    P=(U*p)@V.T
    F=np.zeros((N,N,N))
    for n in range(1,N):
        for k in range(n+1):
            u,v=(n-k)*(n-k+1)//2,k*(k+1)//2
            for i in range(n-k+1):
                F[n,k,i:i+k+1]+=P[u+i,v:v+k+1]
    assert F.min()>=0
    tail=terminal()
    T=np.zeros((N,N))
    for n in range(1,N):
        W=F[n].T@tail[n]
        for f in range(N-n):
            T[n+f,:n+f+1]+=np.convolve(W[:n+1,f], [comb(f,y)*C[4]**y for y in range(f+1)])*float(B[4])**f
    T/=np.power(2048.,np.arange(N))[:,None]
    if a>=4:assert np.allclose(T,np.array([[v[0]*comb(h,r) for r in range(N)] for h,v in enumerate(T)]),rtol=1e-9,atol=0.)
    return T

@cache
def rates(t,q):
    out=[]
    a=max(0,t-10)
    for r in range(q+1):
        if r==1:
            out.append(0.)
            continue
        def fee(e):
            T=block(min(a,4),e if a<4 else 1.)
            return fsum(T[h,r]*2.**(max(0,a-4)*h)*perm(q-r,h-r)*factorial(r) for h in range(r,q+1))
        out.append(fee(1-1/r if r else 1.))
    return out

if __name__=='__main__':
    for t in range(10,18):
        print(t,rates(t,20)[:5],flush=True)
