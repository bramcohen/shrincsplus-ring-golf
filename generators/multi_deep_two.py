"""Two full additional blocks under the necessary outer-marker relaxation."""
from multi_deep_block import *
from pathlib import Path
@cache
def cols(bas):
 src=inspect.getsource(load.__wrapped__)
 src=src.replace('return X[:,used]', 'return a[used].astype(float),b[used].astype(float),X[:,used]').replace('def load():','def columns():').replace('[0][8]',f'[0][{bas//4}]')
 ns=dict(globals())
 exec(src,ns)
 return ns['columns']()
@cache
def layers(bas,q):
 c,d,X,Y,p,masks,T=cols(bas)
 A=np.zeros((10,len(p)))
 B=A.copy();D=A.copy()
 A[:4]=X;B[:4]=Y;D[:4]=X/256
 for i in range(4):
    t=bas+1+i
    g=2.**(-1-J[i])
    goal=.5-q*g-(cap(q,t+10,512)/1024 if t<36 else 0)
    assert goal>0
    for j in range(J[i]+1):
        w=2.**-j
        y=lambda z:min(1.,max(0.,z-g)/goal)
        a=1 if not j else 2*y(w/2)+((1<<(j-1))-1)*y(w)
        b=(1 if not j else max(y(w/2), y(w) if j>1 else 0))*2.**(j-(9 if t<36 else 8))
        A[1+i+j]+=a*masks[i]
        D[1+i+j]+=b*masks[i]
 return A,B,D,p,c,d,T
def powers(a):
 return np.cumprod(np.vstack([np.ones_like(a)]+[a]*MAX)/np.array([1,*range(1,N)])[:,None],axis=0)
@cache
def fixed(bas,q):
 A,B,D,p,c,d,T=layers(bas,q)
 C=powers(c);F=powers(d)
 U=np.stack([C[k-i]*F[i]*float(factorial(k))*p for k in range(N)for i in range(k+1)])
 V,W,Y=map(powers,(A.sum(0),B.sum(0),D.sum(0)))
 S=np.stack([V[n-j-l]*W[j]*Y[l]for n in range(N)for j in range(n+1)for l in range(n-j+1)])
 Z=U@S.T
 Z[0,0]=0
 assert Z.min()>-1.e-12
 Z=np.maximum(Z,0)
 P=np.zeros((N,N,N,N))
 x=0
 for k in range(N):
    for i in range(k+1):
        z=0
        for n in range(N-k):
            for j in range(n+1):
                P[k,n,i+j,:n-j+1]+=Z[x,z:z+n-j+1]
                z+=n-j+1
        x+=1
 # Also permit previously prescribed centers to return once they depart.
 # Rebuild the tensor by adding the contributions with positive prescribed reuses.
 for l in range(1,N):
    x=0
    for k in range(N):
        for i in range(k+1):
            if k-i>=l:
                scale=comb(k-i,l)/256.**l
                z=0
                for n in range(N-k):
                    for j in range(n+1):
                        P[k,n,i+j,l:l+n-j+1]+=Z[x,z:z+n-j+1]*scale
                        z+=n-j+1
            x+=1
 return P
def contract(P,T):
 R=np.zeros_like(T)
 for v in range(N):
    Q=T[:,:N-v]*0
    for l in range(N-v):Q[:,l]=T[:,l+v]*float(perm(l+v,l))
    R[:,v:]+=np.einsum('knil,il->kn',P[:,:N-v,:,:N-v],Q)
 for k in range(N):R[k,N-k:]=0
 return R
@cache
def second(q):
 return contract(fixed(32,q),cols(32)[-1])
src=inspect.getsource(transfer)
src=src.replace('matrices(q)','layers(28,q)').replace('D,p,fee=', 'D,p,c1,d1,fee=').replace('price=(','fee=second(q)\n    price=(')
ns=dict(globals())
exec(src,ns)
exec(inspect.getsource(run),ns)
transfer=ns['transfer']
run=ns['run']
if __name__=='__main__':
 print('terminal',flush=True)
 S=second(28)
 print([fsum(S[k,n]*perm(28-k,n)/2048**n for n in range(N-k))for k in range(4)],flush=True)
 out=csv.writer(open('multi_deep_two.csv','w'))
 for e in (.5,.75,.875):
    f=run(28,e)
    for h,v in enumerate(f):out.writerow([e,h,*v])
    print(e,fsum(v[0]*perm(28,h)/2048**h for h,v in enumerate(f)),flush=True)
