"""First ordinary word. First deep sibling failure t=2,3,4, granting every later slot through four."""
from decide import specs
from itertools import product
from functools import cache
from math import comb,perm,fsum,isclose
import csv
import numpy as np
from cohort_price import readcsv
R={(int(r['width']),int(r['q']),int(r['t'])):float(r['A0'])for r in readcsv('stage_moments')}
caps,s,w=specs('Uniform12')[0][0]
words=[v for v in product(*(range(u+1)for u in caps))if sum(v)==s]
assert len(words)==len(w) and sum(w)==255

@cache
def law(t):
    # Exact numerator over all helper prefixes for this target mask
    mask=(1<<(t-1))-1
    den=sum(w)<<t
    hist={}
    for p,mass in zip(words,w):
        for f in range(mask+1):
            sta=dep=0
            for a,n in zip(words,w):
                missed=sum(1<<j for j in range(t)if a[j]<p[j])
                if missed&f==f and missed&(mask+1):sta+=n
                for j in range(t-1):
                    if f>>j & 1 or (missed&f)&((1<<j)-1)!=f&((1<<j)-1):continue
                    dep+=n<<(t-1-j)
            hist[sta,dep]=hist.get((sta,dep),0)+(-1)**f.bit_count()*mass
    H=np.zeros((29,29))
    for c in range(29):
        for i in range(c+1):
            num=comb(c,i)*sum(weight*a**i*b**(c-i) for (a,b),weight in hist.items())
            assert num>=0
            H[c,i]=num/(sum(w)*den**c)
    return H
@cache
def pop(u,q,t):
    G=law(t)
    F=np.array([comb(q,c)*(u-1)**(q-c)/u**q*G[c] for c in range(q+1)])
    return F
@cache
def assignment(y,x,z,m):
    # y initially noncenter, x early drop and marker eligible, z later drops or ineligible.
    v=np.zeros(30)
    for j in range(max(0,m-y),min(m,x)+1):
        a=comb(m,j)*perm(y,m-j)*perm(x,j)*4**j/2048.**m
        for h in range(y+x+z-m+1):
            v[h]+=a*sum(comb(h,k)*perm(x+z-j,k)*4**k*perm(y-m+j,h-k)for k in range(h+1))/2048.**h
    return v

def emit():
 with open('multi_deep_top.txt','w')as fp:
    for u in (16,32,64):
     for q in range(3,29):
        scales=[R[u,q,t]/pop(u,q,t).sum() for t in range(1,5)]
        assert all(isclose(x,scales[0],rel_tol=1e-10) for x in scales),(u,q,scales)
        for t in range(2,5):
            F=pop(u,q,t)*scales[0]
            P=2.**(t-4)
            for m in range(3,min(10,q)+1):
                H=np.zeros((30,30))
                for c,i in zip(*np.nonzero(F)):
                    c=int(c);i=int(i)
                    for k in range(i+2):
                        v=F[c,i]*comb(i+1,k)*P**k*(1-P)**(i+1-k)
                        x=c-i if m+t>=13 else 0
                        H[k]+=v*assignment(q-c,x,c+1-k-x,m)
                for k in range(q+2-m):
                    print(t,u,q,k,0,m,*H[k,:q+2-k-m],file=fp)
if __name__=='__main__':emit()
