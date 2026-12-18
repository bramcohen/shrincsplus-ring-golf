"""Backward continuation with first-hit markers, exact missing masks and dormant returns."""
from multi_deep_two import *
from math import comb
@cache
def masks(bas):
 src=inspect.getsource(load.__wrapped__)
 src=src.replace('return X[:,used]', 'return a[used].astype(float),b[used].astype(float),X[:,used]').replace('def load():','def columns():').replace('[0][8]',f'[0][{bas//4}]')
 src=src.replace('len(Q),5','len(Q),16').replace('for h in range(degree+1):cs[ii,h]+=mass*comb(degree,h)*(-1)**(degree-h)','for h in range(16):\n                if h&mask==h:cs[ii,h]+=mass*(-1)**(degree-h.bit_count())')
 src=src.replace('used=cs[:,0]!=0','used=np.any(cs!=0,axis=1)').replace('cs[used,0]', 'cs[used]')
 src=src.replace("    ns=dict(vars(core))", """    src=src.replace('len(Q),5','len(Q),16').replace('for h in range(degree+1):cs[ii,h]+=mass*comb(degree,h)*(-1)**(degree-h)', 'for h in range(16):\\n                if h&mask==h:cs[ii,h]+=mass*(-1)**(degree-h.bit_count())')
    ns=dict(vars(core))""")
 ns=dict(globals())
 exec(src,ns)
 return ns['columns']()
@cache
def ordinary(bas,prescribed=False):
 c,d,X,Y,p,_,T=masks(bas)
 a,b=X.sum(0)-(c if prescribed else 0),Y.sum(0)-(d if prescribed else 0)
 A,B,C,D=map(powers,(a,b,c,d))
 U=np.stack([C[k-i]*D[i]*float(factorial(k)) for k in range(N)for i in range(k+1)])
 V=np.stack([A[n-j]*B[j]for n in range(N)for j in range(n+1)])
 Z=np.stack([(U*m)@V.T for m in p.T])
 P=np.zeros((16,N,N,N))
 x=0
 for k in range(N):
    for i in range(k+1):
        z=0
        for n in range(N-k):
            P[:,k,n,i:i+n+1]+=Z[:,x,z:z+n+1]
            z+=n+1
        x+=1
 assert np.allclose(P[:,0,0,0],[0]*15+[1])
 P[:,0,0,0]=[0]*15+[1]
 return np.maximum(P,0)

def prod(S,T):
 out=np.zeros_like(S)
 for n,l in zip(*np.nonzero(T)):
    out[n:,l:]+=T[n,l]*S[:N-n,:N-l]
 return out
one=np.zeros((N,N));one[0,0]=1
def mono(a,b):
 M=np.zeros_like(one);M[1,0]=a;M[1,1]=b
 return M
@cache
def slot(t,i,z,e,relax):
 # effective marker widths in units 1/1024
 J0=J[i-1]+(1 if i==4 and relax else 0)
 d=1<<(9-J0)
 goal=512-(cap(28,t+10,512)if t<36 else 0)-d*(28+(relax if i==4 else 0))
 assert goal>0
 def price(j):return 1+z*2.**(-e*(i+j))
 def returnfee(j):return 2.**(j-(9 if t<36 else 8))
 direct=mono(price(0),price(0)*returnfee(0))
 weights=defaultdict(lambda:[0.,0.])
 for j in range(1,J0+1):
    for n,w in ((2,512>>j),((1<<(j-1))-1,1024>>j)):
        if n and w>d:
            weights[w-d][0]+=n*price(j)
            weights[w-d][1]+=price(j)*returnfee(j)
 groups=sorted(weights,reverse=True)
 @cache
 def choose(g,v,limit):
    if v<=0:return one
    if limit==0:return one*0
    if g==len(groups):return one*0
    x=groups[g];A,B=weights[x]
    out=one*0
    p=one
    for n in range(1+min(limit,(v+x-1)//x)):
        out+=prod(choose(g+1,v-n*x,limit-n),p)
        p=prod(p,mono(A,B))/(n+1)
    return out
 return direct+choose(0,goal,28)

@cache
def falling():
 a=np.zeros((N,N))
 for h in range(N):
    for l in range(h+1):a[h,l]=perm(h,l)
 return a
@cache
def exchange():
 a=np.zeros((N,N,N))
 for d in range(N):
    for l in range(d+1):
        for h in range(l,N):a[d,l,h-l]=comb(d,l)/256**l*float(perm(h,l))
 return a
def transformed(T,M):
 # h = f + l + u. f fresh suffix contacts, l ordinary reuses, u marker reuses.
 # Retain f and l plus number of activated markers n. Coefficients include dormant return fees.
 C=np.zeros((N,N,N))
 for n,u in zip(*np.nonzero(M)):
    h=N-n
    for l in range(h):
        v=min(h,N-u-l)
        if v>0:C[:,n:n+v,l]+=T[:,l+u:l+u+v]*(M[n,u]*falling()[l+u:l+u+v,u+l])
 Y=np.array([[comb(d,l)/256**l for d in range(N)]for l in range(N)])
 return C@Y

def priceblock(bas,T,relax=6):
 P=ordinary(bas,True)
 R=np.zeros_like(T)
 for val in ([0,relax] if relax else [0]):
    S=[slot(bas+i,i,0,.5,val)for i in range(1,5)]
    Z=[one]
    for j in range(1,16):Z.append(prod(Z[j&(j-1)],S[(j&-j).bit_length()-1]))
    for m in range(16):
      pieces=[(0,Z[m])] if not m&1 else []
      if m&1:
        for num in [2,6,28]:
            F=S[0].copy()
            F[:{2:1,6:3,28:7}[num]]=0.;F[num+1:]=0.
            pieces.append((num,prod(Z[m-1],F)))
      for num,M in pieces:
        Q=transformed(T,M)
        for n in range(N):
            for k in range(N-n):
                if relax and bool(k+n<=relax-num)!=bool(val):continue
                i=np.arange(k+n+1)
                R[k,n:]+=P[m,k,n,i]@Q[i,:N-n,k+n-i]
 return R
if __name__=='__main__':
 T=cols(32)[-1]
 for b in (32,28):
    T=priceblock(b,T)
    print(b,[fsum(T[k,n]*perm(28-k,n)/2048**n for n in range(N-k))for k in range(4)],flush=True)
    np.save('multi_deep_split'+str(b),T)
