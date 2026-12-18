"""Independent, directed integer estimates for the lazy Uniform2754 owner search.
Run python3 -B uniform2754_cost.py. All calls are charged as blocks.
Uses the existing Alias29 HT fees, no imported candidate pricing scripts.
"""
from fractions import Fraction as F
from math import comb, perm, log2, isqrt
from functools import cache
import sys
assert __debug__
assert sys.argv[1:] in [[],["--sparse"]]
sparse=bool(sys.argv[1:])
checkpoints=0
B=3744996
S=2**96
def ceil(n,d):return (n+d-1)//d
def mul(a,b):return ceil(a*b,S)
def power(x,n,up=True):
    v=S
    while n:
        if n%2:v=(v*x+(S-1)*up)//S
        n//=2
        x=(x*x+(S-1)*up)//S
    return v
def upow(x,n):
    v=2**672
    t=ceil(x.numerator*v,x.denominator)
    r=v
    while n:
        if n%2:r=ceil(r*t,v)
        t=ceil(t*t,v)
        n//=2
    return F(r,v)
# Bound the unit cost via log(2) = 2 atanh(1/3), then exp.
l=sum(F(2,(2*i+1)*3**(2*i+1)) for i in range(40))
x=16*l/B
X=16*(l+F(3,3**81))/B
assert x<X<F(1,300000)
def expbounds(t):
    a=b=F(1)
    for j in range(1,10):
        a*=t/j
        b+=a
    return b,b+a
Z=int(expbounds(x)[0]*S)
U=int(expbounds(X)[1]*S)+1
assert S<Z<=U and U-Z<=2
assert F(U,S)<F(10000029613885,10**13)
N=722181
kh=2**24//131
nx=3200990800998976256042389329134010
ns=3175861515109864899717998550155069
hit=F(kh*ns,2**144)
assert kh*nx*54398<2**144 and F(nx-ns,nx)<=F(78505,10**7)
sr=[F(i,10**10) for i in (11938438556,12003181686)]*2
caps=((9667,2319,1183,616,25,5),(9667,2319,1183,162,274,17,5),(9667,2319,1183,162,77,211,15,5))
bits=((7,9,9,8,0,0),(7,9,9,4,8,0,0),(7,9,9,4,4,8,0,0))
# Positive-width coefficient parameters (X*4096, t*4096, exponent).
witnesses={(7,9667,N):(537385,4066,36),(9,2319,9667):(25477,3808,36),
 (9,1183,2319):(12913,3541,36),(4,162,1183):(93050,3740,36),
 (4,77,162):(41538,3383,36),(8,616,1183):(14733,3400,33),
 (8,274,162):(6571,2481,39),(8,211,77):(5012,2027,39)}
@cache
def missing(b,m,n):
    if not b:
        assert m*m>=n
        return F(0)
    a,t,e=witnesses[b,m,n]
    # Numerator > 0. Round the complete-exponential series up on each axis.
    D=4096;R=2**128
    f=max(100,ceil(2*a,D)+45)
    assert 0<t<=D and 2*a<=f*D
    y=a*R//D
    p=0
    s=R
    for i in range(f+1):
        v=w=R
        for j in range(1,f+1):
            v=ceil(v*y,R*j)
            w+=v
        p+=ceil(s*(w+v),R)*(1+(i==f))
        s=ceil(s*a,D*(i+1))
        y=ceil(y*t,D)
    for _ in range(b):p=ceil(p*p,R)
    v=w=R
    for i in range(1,m+1):
        v=(v*a<<b)//(D*i)
        w+=v
    # Use exact t^(n-1) with no underflow.
    assert (p*R << (e+12*(n-1)))<=w*w*t**(n-1)
    return F(1,2**e)
def interval(rowcap,b,C,A):
    """Return moments of descendant work, excluding the output at the current node."""
    r=1<<b
    rate=U if b else power(U,8)
    P=[S]
    for s in range(1,2*C+1):P.append(mul(P[-1],rate))
    G=[mul(P[s],mul(A[(s+1)//2],A[s//2])) for s in range(2*C+1)]
    assert G==sorted(G)
    if b==0:
        # The first s with floor(s*s/4) >= T.
        return [S]+[G[isqrt(4*t-1)+1] for t in range(1,rowcap+1)]
    row=[S]
    global checkpoints
    t=1
    while len(row)<=rowcap:
        a=(t-1)*r
        start=isqrt(4*a+3)+1
        z=G[start]*S
        # Cantelli upper bound sampled densely, then every gap/32.
        s=start
        while s<2*C:
            nm=s*s//4
            v=nm*(r-1)
            d=nm-a
            assert d>0
            stop=min(2*C,s+max(1,(s-start)//(16 if sparse else 32)))
            checkpoints+=1
            z+=ceil(S*v,v+d*d)*(G[stop]-G[s])
            s=stop
        row.extend([max(row[-1],ceil(z,S))]*(t+1-len(row)))
        t=min(rowcap,t+1+(t//260 if sparse else 0))
    return row
def top(C,A,b):
    r=1<<b
    y=1-(1-hit)*F(U,S)
    assert 0<y<1
    # exp(-a) <= 1-a+a²/2. exp(b) <= 1/(1-b) for b < 1.
    a=y/r
    n0=int((1-a+a*a/2)*S)+1
    n1=int(S/(1-y*y/(2*r)))+1
    assert n0<S<n1
    prev=S;tail=S;total=S*S
    z=S
    for s in range(1,2*C+1):
        z=mul(z,U)
        n,m=(s+1)//2,s//2
        nextval=mul(z,mul(A[n],A[m]))
        total+=tail*(nextval-prev)
        prev=nextval
        if m and (not sparse or (s%16==0 and n<=8191)):
            k=power(n1,n*m*m)
            fac=S+ceil((k-S)*(r+m-1),r*m)
            tail=min(tail,mul(fac,power(n0,n*m)))
    return F(total,S*S)*hit*F(U,S)/y
def owner(i):
    c=caps[i];bs=bits[i];u=16<<i
    assert len(c)==len(bs)
    count=0;loss=F(0);couple=F(0)
    for d,(b,m,n) in enumerate(zip(bs,c,(N,)+c[:-1],strict=True)):
        loss+=(1<<d)*missing(b,m,n)
        weight=8 if not b else 1
        sites=2<<d
        count+=sites*weight*m
        couple+=F(sites*weight*comb(m,2),2**126)
    assert couple<F(1,2**90)
    loss+=couple
    fail=loss+upow(1-hit,N)
    assert fail<=F(1,2**19) and fail+F(78505,10**7)**14<F(1,2**19-1)
    assert count==[56890,63258,82234][i]
    A=[S]*(c[-1]+1)
    for j in range(len(c)-1,0,-1):
        A=interval(c[j-1],bs[j],c[j],A)
    cost=top(c[0],A,bs[0])+loss*F(power(U,N+count),S)
    fee=0
    for k in reversed(range(17)):
        if F(power(Z,fee+2**k,False),S)*sr[0]<cost:fee+=2**k
    fee+=1
    assert F(power(Z,fee,False),S)*sr[0]>=cost
    print('owner',u,'hard',count,'loss bits',round(-log2(loss),6),'coupling bits',round(-log2(couple),6),'failure before refusals',round(-log2(fail),6),'moment',round(float(cost),10),'fee',fee,'adjusted',fee-49*u+1,flush=True)
    return fee,count
def ring(u):
    return sum(min(2049,u<<(i+1))*(k+1) for i,k in enumerate([7]*4+[6]*4+[8]*24+[7]*12+[11,35]))
def tilt(n):
    return F(power(U,n),S)
@cache
def components(i):
    leaves=(512,992,512,412)[i]
    steps=(1113,924)[i%2]
    tree=leaves*(steps+2)+leaves+ceil(leaves,12)+leaves-2
    fee=(33024,36375,35769,12478)[i]
    hard=(124152,155688,146200,101364)[i]
    cap=(898520,1064219,1328199,1)[i]
    return tilt(tree+fee),tilt(tree+hard+cap+1),tilt(steps+15)
@cache
def digest(K):
    assert K%29==0
    n=2**81*39*135*255**15*16773*K
    T=(2**50//(39*135*255**3))*(2**63//255**6)//K
    assert n*T<=2**256 and ceil(131<<21,5*T)<=557
    return F(n,2**256),T
def moment(K,fees,reserve=0,legacy=False):
    weights=[F(x*y,29*4992*2160)for x,y in zip((299520,105984,3200),(745,820,828))]
    assert sum(weights)==1
    assert 960*820+32*828<=29*4992*6 and 828<=29*36
    # All old upper fees are already success envelopes except Sr.
    T,C,Y=zip(*(components(i) for i in range(4)))
    D=[ring(u)-48*u+reserve+1 for u in (16,32,64)]
    if legacy:D=[d+2049+u-1 for d,u in zip(D,(16,32,64))]
    assert min(d+f for d,f in zip(D,fees))>=max(D)
    avg=sum(w*tilt(d+f) for w,d,f in zip(weights,D,fees))
    p=[F(1,2**b)+F(q,10**7)**14 for b,q in zip((19,23,28,34),(78505,140290)*2)]
    assert all(x<=F(1,2**b-1) for x,b in zip(p,(19,23,28,34)))
    failure=[p[0]*tilt(N+82234+1)*Y[0],p[1]*C[0]*Y[1],p[2]*C[1]*Y[2],p[3]*C[2]]
    a=digest(K)[0]
    z=F(U,S)
    reused=tilt(max(D)+82234)*tilt(N+82234+1)
    v=F(1)
    for j in reversed(range(26)):
        tail=sr[2]*T[1]*(sr[3]*T[2]*tilt(154)+failure[3]*v)+failure[2]*v
        fresh=sr[0]*(sr[1]*T[0]*tail+failure[1]*v)+failure[0]*v
        old=reused*(C[0]*(tail+Y[1]*v)+Y[0]*v)
        den=1/z-1+a-a*j*F(6,2160)
        assert den>0
        m=a*(avg*fresh+F(j*36,4992*2160*512)*old)/den
        v=F(ceil(m.numerator*10**12,m.denominator),10**12)
        assert v>=1
    return T[3]*z*v
def check(res):
    assert tuple(map(ring,(16,32,64)))==(780911,795510,810365)
    fees=tuple(t[0] for t in res)
    model=tuple(f+49*u-1 for f,u in zip((30396,33088,42380),(16,32,64)))
    assert all(x<=y for x,y in zip(fees,model))
    for K,prices,legacy in [(4379,model,True),(4379,model,False),(4321,model,False),(4292,model,False)]+[(k,fees,False)for k in range(4263,4380,29)]:
        lo=-20000; hi=20000
        while lo+1<hi:
            mid=(lo+hi)//2
            if moment(K,prices,mid,legacy)<65536:lo=mid
            else:hi=mid
        print('K',K,'T',digest(K)[1],'original fees',prices==model,'legacy padding',legacy,'upper',round(float(moment(K,prices,0,legacy)),6),'reserve',lo,'upper at reserve',round(float(moment(K,prices,lo,legacy)),6))
def retry(K):
    Z=2**18*4992*2160
    sizes=(512*992*512*412,992*512*412,512*412,412)
    def tail(i,n,k):return F(comb(sizes[i],k),comb(n,k)*(2**(19,23,28,34)[i]-1)**k)
    unusable=sum(tail(i,n,k)for i,(n,k)in enumerate(zip((614408,146,13,6),(110,121,13,6))))
    p=F(36*(614407+512*145),Z)
    s,t=F(6,512*2160),F(6,2160)
    skip=5*t+12*s
    reject=sum(comb(26,i)*comb(26-i,j)*perm(5,i)*perm(12,j)*t**i*s**j*p**(26-i-j)/(1-skip)**26*min(tail(3,i,i),tail(2,j,j)) for i in range(6) for j in range(13))
    exhaust=upow(1-digest(K)[0]*(1-skip-p),2**26)
    assert unusable<=F(1,2**160) and (reject+exhaust)*2**256<F(1,2**175)
    total=unusable+(reject+exhaust)*2**256+F(1+2**256,2**400)+F(1,2**132)
    assert total<F(1,2**128)
    print('K',K,'unusable bits',round(-log2(unusable),6),'all-message retries bits',round(-log2((reject+exhaust)*2**256),6),'exhaustion bits per message',round(-log2(exhaust),6),'completeness bits',round(-log2(total),6))
if __name__=='__main__':
    result=[owner(i)for i in range(3)]
    print('sparse',sparse,'Cantelli checkpoints',checkpoints)
    check(result)
    retry(4379)
    retry(4321)
    retry(4292)
