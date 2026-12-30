"""Recompute the specialised slot graph and compare each rate field."""
from functools import lru_cache
from math import ceil, prod
from pathlib import Path
import argparse
import ast
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from J3Rates2752 import F, constants, fee24, schedule


def pack(xs,w):
    return sum(x<<(w*i) for i,x in enumerate(xs))


def field(x,i,w):
    return (x>>(w*i)) & ((1<<w)-1)


def merge(a,b,n,w):
    g = ((1<<(n*w))-1)//((1<<w)-1) << (w-1)
    t = (g+a-b) & g
    return b^((a^b)&(t-(t>>(w-1))))


def largest(x,n,w):
    while n>1:
        n=(n+1)//2
        x=merge(x&((1<<(n*w))-1),x>>(n*w),n,w)
    return x


def table(name):
    path='Uniform2752InteriorBandTransportCheck'+('G' if name=='JG' else '')+'.lean'
    src=(Path(__file__).resolve().parents[3]/'src'/path).read_text()
    rows=ast.literal_eval(next(line for line in src.splitlines()
                               if line.startswith('def '+name+' ')).split(':= ')[1])
    def transpose(x):
        return len(x),tuple(pack(col,48) for col in zip(*x,strict=True))
    return [transpose(g) for g in rows] if name=='LN' else transpose(rows)


N,G,L=map(table,['JN','JG','LN'])


def dot(coeff,d):
    return sum(n*field(d,i+2,32) for i,n in enumerate(coeff))


@lru_cache(None)
def rebase(q,c):
    return [(n,[(key,pack((field(coeff,i,w) for i in range(n)),160)) for key,coeff in pairs])
            for n,w,pairs in F.tariff(q,c)[1]]


def root(n,k):
    if n==0:
        return 1
    if k==1:
        return n
    z=1<<((n.bit_length()+k-1)//k)
    for _ in range(7):
        z=((k-1)*z+n//(z**(k-1)))//k
    y=z+(z**k<n)
    if y and (y-1)**k<n<=y**k:
        return y
    return F.X.root(n,k)


@lru_cache(32768)
def ordinary(q,c,y):
    v=y[2:]
    h=(fee24(constants(q,c)[0],v)+287)//288 + ((y[0]+y[1])<<128)
    x=(max(v[:4]),max(v[4:6]),v[6],v[7])
    args=[]
    for r,(n,pairs) in enumerate(rebase(q,c),1):
        z=sum(coeff*prod(x[i] for i in key) for key,coeff in pairs)
        args.append(F.ceildiv(largest(z,n,160)<<(45*r), h*F.COMMON**r))
    scale=max(1,args[0],root(args[3],4))
    for r in [3,2]:
        if args[r-1]>scale**r:
            scale=root(args[r-1],r)
    d=[F.ceildiv(a<<153,h) for a in y[:2]]
    d.extend(F.ceildiv(a*b*scale,1<<20) for a,b in zip(v,F.SHAPE,strict=True))
    assert max(d)<1<<31
    return pack(d,32),F.ceildiv(h,1<<56)


def complete(height,r):
    if height==1:
        return r<<72
    a,w=r,16
    for _ in range(height-1):
        a=(r<<(2*w-16)) + ((r*a)<<(w-15)) + a*a
        w*=2
    return F.ceildiv(a*r<<88,1<<(w+16))


def graph(k,q,e,j,tr):
    u=16<<k
    basic=F.X.basic(u,q)
    direct=F.X.allowances(tr)
    cover=F.X.F.coverage(q)
    donors=[]
    delays=[]
    rep=pack([1]*8,48)

    def d(i):
        return donors[i] if 0<=i<36 else 0

    def mask(b,i):
        lag=b-i//4
        if 1<=lag<=3:
            return pack([(f>>(lag-1))&1 for f in range(8)],48)
        return rep

    @lru_cache(None)
    def short(i):
        a=b=0
        for m in range(4):
            value=dot(N[1][8*m:8*m+8],d(i-m))
            if i//4==(i-m)//4:
                a+=value
            else:
                b+=value
        return [largest(x,N[0],48) for x in (a,b,a+b)]

    @lru_cache(None)
    def site(b,s):
        if not basic[s]:
            return 0
        v=basic[s]+e*(s>=11)+2*(k==0 and 11<=s<=14)
        if 10<=s-j<=19:
            v+=direct[s-j]
        z=rep*(ceil(v*(1<<25))+(1<<20)-1)
        i=s-10
        if i>=0:
            a,c=mask(b,i),mask(b,i-4)
            z+=a*(field(d(i),0,32)+3*field(d(i),1,32))
            z+=mask(b,i-1)*field(d(i-1),1,32)
            z+=sum(r*m for r,m in zip(short(i),(a&~c,c&~a,a&c),strict=True))
            for m in range(6):
                if i-4-m>=0:
                    z+=mask(b,i-4-m)*delays[i-4-m][m]
        result=(z>>20)&(rep*((1<<28)-1))
        assert not result&(rep*(((1<<28)-1)^65535))
        return result

    slots=[]
    for t in range(44):
        selected=0
        costs=[]
        for f in range(8):
            if j==t:
                fee,top=1<<88,65536
            else:
                words=[field(site(t//4,s),f,48)
                       for s in range(t,t+2 if t<j else min(t+10,46))]
                top=max(words)
                if t<j:
                    count=sum(bool(x) for x in words)
                    selected=pack([1<<24,1<<24],32) if count==2 else count<<57
                    fee=top*count<<72
                elif t<36:
                    y=words[:2]+[words[9]]+[max(words[m],words[m+1]) for m in range(8,1,-1)]
                    vec,fee=ordinary(q,cover[t],tuple(max(32,x) for x in y))
                    selected=merge(selected,vec,10,32)
                else:
                    fee=complete(44-t,max(words[2:]))+(sum(words[:2])<<72)
            assert top<1<<17 and fee<1<<95
            costs.append((fee,top))
        slots.append(tuple(costs))
        if t<36:
            donors.append(selected)
            delays.append([largest(dot(row,selected),n,48) for n,row in L])

    arr=tuple(tuple(field(site(i//4,i),f,48) for i in range(44)) for f in (1,3,5,7))
    front=[]
    for f in range(8):
        cut=4*(j//4)+11
        end=j+(3 if tr else 10)
        def bound(lo,hi):
            return F.ceildiv(max((field(site(j//4,i),f,48) for i in range(lo,hi)),default=0),32)
        front.append((bound(j+1,min(end,cut)),bound(cut,end)))
    guard=[]
    for f in [3,7]:
        def at(n):
            return d(44-n) if field(mask(11,44-n),f,48) else 0
        g=sum(dot(G[1][8*i:8*i+8],at(i+9)) for i in range(5))
        total=largest(g,G[0],48)
        for lag,m,n in [(9,3,7),(10,1,3),(11,0,1)]:
            total+=m*field(at(lag),0,32)+n*field(at(lag),1,32)
        total+=sum(delays[30-i][i] for i in range(6) if field(mask(11,30-i),f,48))
        bias=basic[44]+3*e+(direct[44-j] if 10<=44-j<=19 else 0)
        guard.append(F.ceildiv(total+ceil(bias*(1<<25)),1<<25))
    return tuple(slots),arr,tuple(front),tuple(guard)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--pair',nargs=2,type=int)
    parser.add_argument('--all',action='store_true')
    opt=parser.parse_args()
    bands=list(schedule())
    cases=bands[::109] if not opt.pair else [x for x in bands if x[:2]==tuple(opt.pair)]
    if opt.all:
        cases=bands
    for index,(k,q,e,j,t) in enumerate(cases,1):
        answer=graph(k,q,e,j,t)
        ref=F.P.rates(16<<k,q,e,j,t,cover_price=F.price)
        for i in range(4):
            assert answer[i]==ref[i],(k,q,e,j,t,i)
        if index%500==0:
            print('checked',index,flush=True)
    print('full rate vectors matched',len(cases))
