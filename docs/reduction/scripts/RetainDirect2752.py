"""Independent literal scans for small loads using the same exported lane files."""
from collections import Counter
from functools import cache
from math import comb, factorial, perm
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import weight
from Uniform2754WorkerThreeMenu import sparse,front,rear


def picks(n,tag):
    for a in range(tag+1):
        for b in range(n-tag+1):
            yield a+b,a,comb(tag,a)*comb(n-tag,b)*4**a*2**b


def scan(q,state,rate):
    k,i,g,c,f,m,h=state
    free=q-k-i-g-c
    for t,r,x in picks(g,m):
        for e,z,y in picks(c,h):
            for old in range(free+1):
                n=t+e+old
                yield n,t,r,e,z,x*y*comb(free,old)*rate**old


def direct(q,directory):
    assert 3<=q<=7
    def data(name,*shape):
        return np.fromfile(directory/name,dtype='float64').reshape(shape)
    root=data('a0',29,29,2)
    A=data('a4',29,29,29,29,16,2)
    B=data('last',29,29,29,29,16)
    init=[list(map(float,x.split())) for x in (directory/'table').read_text().splitlines()[:7]]
    start=Counter()
    for index,u in enumerate((16,32,64)):
        lane=data('a'+str(index+1),29,29,29,29,1,2)
        w=Counter()
        for k in range(1,q+1):
            cost=float(weight(u,q))*comb(q,k)*(u-1)**(q-k)/u**q
            for j in range(k+1):
                for z in range(2):
                    w[j,k-j,0,0,z,0,0]+=cost*root[k,j,z]
        rates=[u/(u-1),u/(u-1),(2*u-1)/(2*u-2),(32*u-31)/(32*u-32),1,1]
        for step,rate in enumerate(rates):
            fresh=Counter()
            for state,mass in w.items():
                if not mass:
                    continue
                k,i,g,c,f,m,h=state
                for n,t,r,_,_,mult in scan(q,state,rate):
                    for j in range(k+n+1):
                        for z in range(2):
                            cost=(A if step else lane)[k+n,n,t,j,0,z]
                            if cost:
                                fresh[j,k+n-j,i,g-t,z,f,m-r]+=mass*mult*cost
            w=fresh
        start.update(w)

    @cache
    def fee(k,m,v,limit):
        d=(m&-m).bit_length()-1
        return sparse(q,k,front(q,d,k,0,m,False),rear(q,v,limit,2),0)

    @cache
    def mix(c,low,med,hot,y,installed):
        x=init[min(c,6)]
        for v in [1]*low+[8 if installed else 4]*med+[8]*hot:
            x=[a+v*b/2048 for a,b in zip(x,x[1:])]
        return x[y]

    @cache
    def value(k,j,b,c,a,f,o,h,m,v):
        N=q-k-b
        limit=j+b if j+b<=5 else q
        total=np.zeros(2)
        for p,row in fee(k,m,v,limit).items():
            if p>N:
                continue
            for s,y,raw in row:
                if s>k-j:
                    continue
                mult=raw*perm(k-j,s)*factorial(p)/(2**(84*q)*2048**(s+p))
                for i,_,x in picks(a,f):
                    for r,_,w in picks(o,h):
                        left=p-i-r
                        if 0<=left<=N-a-o:
                            low=N-a-p+i
                            med=k-j-s+a-i
                            hot=j+b-c
                            for z in range(2):
                                total[z]+=mult*x*w*comb(N-a-o,left)*mix(c,low,med,hot,y,z)
        return total

    answer=np.zeros(2)
    for state,mass in start.items():
        k0,i,g,c0,f,m0,h0=state
        for n,t,r,e,z,w in scan(q,state,1):
            k=k0+n
            for j,m,tag in np.argwhere(A[k,n,t]>0):
                j,m,tag=int(j),int(m),int(tag)
                if not m:
                    continue
                mid=(j,k-j,i,g-t,tag,f,m0-r)
                scale=mass*w*A[k,n,t,j,m,tag]
                for b,u,hit,d,l,x in scan(q,mid,1):
                    a=i-u
                    o=min(q-k-b-a,g-t-d+(c0-e if m&3 else 0))
                    h=min(o,m0-r-l+(h0-z if m&3 else 0))
                    for c,v in np.argwhere(B[j+b,b,u]>0):
                        c,v=int(c),int(v)
                        answer+=scale*x*B[j+b,b,u,c,v]*value(k,j,b,c,a,f-hit,o,h,m,v)
    return answer


if __name__=='__main__':
    for q in (3,4,5):
        warm,installed=direct(q,Path(sys.argv[1]))
        print(q,repr(float(warm)),repr(float(installed-warm)),repr(float(installed)),flush=True)
