"""Rebuild installed frames from presence bits with original bills and rates."""
from functools import cache
from math import comb
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from LateLeastFrame2752 import PIN, decode, fields


def read(name):
    return subprocess.check_output(['git','show',f'{PIN}:src/LateDirect{name}.lean']).decode()


def value(d):
    return d if d < 4096 else (2048+d%2048) << (d//2048-1)


def encode(d):
    shift = max(0,(d-1).bit_length()-12)
    code = shift*2048+((d-1)>>shift)+1
    assert 0 < code < 2**19 and value(code-1)<d<=value(code)
    return code


def tri(d):
    return d*(d+1)//2


def banks():
    for part,count in zip(read('Tables').split('heads j :=')[1:],(39512,15660),strict=True):
        h,b = part.split('body j :=')
        heads = fields(h,count,28)
        vals = [value(v) for v in fields(b,sum(x%32 for x in heads),21)]
        yield [tuple((s+(x>>5)%32,vals[(x>>10)+s]) for s in range(x%32)) for x in heads]


detail, pooled = banks()
directory = read('Directory')
a,b,c = directory.split('def key : Directory')[1].split('def indexMap')[0].split('(fun ')[1:]
offset = fields(a,897,14)
ranks = fields(b,2690,14)
keys = fields(c,2690,28)
mapping = fields(directory.split('def indexMap')[1].split('(fun ')[1],2690,12)


def row(n,j):
    word=keys[j]
    age=(word>>1)%4
    k,x,y,z=[(word>>r)%32 for r in (3,8,13,18)]
    if age<3:
        z=min(4*z,max(0,n-k-x-y))
    return age,k,x,y,z,(word>>23)%8


def rank(b,w):
    age,k,x,y,z,t=w
    family=1 if b==1 else 2 if b==2 and age==3 else 0
    z=(z+3)//4 if age<3 else z
    q=2*age+8*k+256*x+8192*y+262144*z+8388608*t+(family<<26)
    return ranks[(q*37300998%2147483647+offset[q*987259338%2147483647%897])%2690]


def inputs(n):
    text=read('Frames'+str(n))
    constants={name:decode(s) for name,s in re.findall(r'private def (d\d+) : Nat := eval% Z "([^"]*)"',text)}
    frames,bills={},{}
    for line in text.splitlines():
        line=re.sub(r'(?<==> )d(\d+)\b',lambda m:hex(constants[m[0]]),line)
        if ': Frame := ⟨' in line:
            head,body,pool=line.split('⟨')[1].split(',(fun ')
            h=constants[head] if head in constants else decode(head.split('"')[1])
            count=sum((h>>(36*g+12))%4096 for g in range(29))
            fine=fields(body,count,38)
            data={}
            for g in range(29):
                start,length,at=[(h>>(36*g+t))%4096 for t in (0,12,24)]
                for r in range(length):
                    for i in range(2):
                        d=(fine[at+r]>>(19*i))%2**19
                        if d:
                            w=row(n,start+r)
                            assert rank(1 if line.startswith('def x') else int(line.split()[1][1:]),w)==start+r
                            assert g==(w[2] if w[0]==1 else 11+w[2])
                            assert (i,w) not in data
                            data[i,w]=d
            for t,d in enumerate(fields(pool,2*(n+1),19)):
                if d:
                    data[t%2,t//2]=d
            frames[line.split()[1]]=data
        if ': Charges := ⟨' in line:
            size,body,pool=line.split('⟨')[1].split(',(fun ')
            bills[int(line.split()[1][1:])]=(fields(body,2*int(size),19),fields(pool,(n+1)*(n+2),19))
    return frames,bills


reverse=fields(directory.split('def indexMap')[1].split('(fun ')[2],811,12)
marker=1<<4096


def lift(n,b,w):
    a,k,x,y,z,t=w
    limit = 5 if n<=10 else 6 if n<=13 else 7
    if b and k+x+y+z>=limit:
        if a==2 and b<=7:
            z=n-k-x-y
        t |= (x>0)+2*(y>0)+4*(a==3 and z>0)
    return a,k,x,y,z,t


def params(u,b):
    den = 4096*(u-1) if b<=2 else 8192*(u-1) if b==3 else 131072*(u-1) if b==4 else 4096
    num = 0 if not b else u if b<=2 else 2*u-1 if b==3 else 32*u-31 if b==4 else 1
    family = 0 if not b else u.bit_length()-4 if b==1 else 4 if b<8 else 5
    return den,num,16*(255 if b<2 else 1445 if b<8 else 2025),family


def ceildiv(x,y):
    return (x+y-1)//y


def page(n,u,b,bills,successor,fallback=False):
    # The one-step default uses the marker itself. A stored page
    # instead uses the threshold of its immediate successor.
    unit=1<<(38*n-151)
    D,num,A,f=params(u,b)
    scale=4*D**n*A**(n+1)
    d1,_,a1,_=params(16,b+1)
    limit=marker if fallback or b in (0,9) else unit*ceildiv(marker,4*d1**n*a1**(n+1)*unit)
    bits=(13 if b<=4 else 5)*n+1
    assert b in (0,10) or (n+1)*(n+2)*(1<<bits)*D**n*A**n*limit < 2**8192

    def invoice(i,w):
        if b<8:
            return 0
        fine,base=bills[b]
        if isinstance(w,int):
            return unit*value(base[n*(n+1)+2*w+i])
        a,k,x,y,z,t=w
        d=k+x+y+z
        assert d<=n
        v=unit*value(base[d*(d+1)+2*k+i])
        if a==3 and k<=3 and x<=5 and d<=8:
            p=mapping[rank(b,w)]
            if 2*p+i<len(fine) and row(n,reverse[p])==w:
                code=fine[2*p+i]
                if code:
                    v=min(v,unit*value(code-1))
        return v

    @cache
    def factor(k,d):
        return D**(n-d)*A**(n-k-d)

    @cache
    def weights(a,k,x,y,z,t):
        # Build the packed flat and diagonal grids at fixed bit widths.
        # tx is carried to children and does not affect these coefficients.
        m=max(0,6-k)
        E=1<<(bits*(m+1))
        T=1<<(bits*m)
        unitD=D//2048
        pairs=[]
        def add(age,v,count):
            p=0 if age==2 and v!=4 else v*unitD
            q=unitD if age==3 else v*unitD
            pairs.append((p,q,count))
        def chunk(age,hot,count):
            if count:
                add(age,4 if hot else 1,1)
                add(age,1,count-1)
        if a==1:
            add(0,4,min(z,1))
            chunk(3,True,max(0,z-1))
        else:
            chunk(2,t&2,y)
            chunk(3,a==2 or t&4,z)
        pairs.append((num,num,n-k-x-y-z))
        flat=diag=bound=1
        for p,q,r in pairs:
            flat *= (1+p*E+q*T)**r
            diag *= (1+(max(p,q)<<bits))**r
            bound *= (1+p+q)**r
        assert bound < 1<<bits
        def digit(v,s):
            return (v>>(bits*s))% (1<<bits)
        return ([(d,e,digit(flat,m*d+e)) for d in range(min(n+1,m)) for e in range(d+1)],
                [(d,digit(diag,d)) for d in range(m,max(0,11-k))])

    @cache
    def poolterms(i,k,d):
        return [(o,s,v) for o in range(2)
                for s,v in pooled[4*435*(f-1)+4*(tri(k+d)+k)+2*i+o] if s<=k+d]

    @cache
    def tail(i,k,cut):
        r=n-k
        h=min(2,r)
        p=4*(D//2048)
        q=D//2048
        R=(1+2*p)**h*(1+2*q)**(r-h)+1
        Z=(1+p*R)**h*(1+q*R)**(r-h)
        total=0
        for d in range(cut,r+1):
            coef=Z//R**d%R
            if coef:
                total+=coef*factor(k,d)*sum(v*successor(o,s) for o,s,v in poolterms(i,k,d))
        return total

    def fine(i,w):
        # Evaluate two separate channels. Only the false channel clips
        # each product. The safe bound above precludes a carry into true.
        a,k,x,y,z,t=w
        assert k+x+y+z<=n
        raw=tail(i,k,max(0,11-k)) if b else 0
        low,mid=weights(a,k,x,y,z,t&6) if b else ([(0,0,1)],[])
        for d,e,coef in low:
            if not coef:
                continue
            j=k+d
            age=min(3,a+1) if (not b or j<=5) and j+x+y<=9 else 1
            if age==1:
                yy,zz,tt=0,min(n-j,4*((x+(z if a==1 else y)+3)//4)),0
            elif age==2:
                yy,zz,tt=x,min(n-j-x,4*((z+3)//4)),2*(t&1)
            else:
                yy,zz=x,min(y,n-x-j)
                tt=2*(t&(3 if zz else 1))
            base=8*k if not f else 8*(29+(f-1)*286+j*(j+1)*(j+2)//6+tri(d)+e)
            v=sum(rate*successor(o,s if s>10 else (age,s,j-s,yy,zz,tt+tag))
                  for o in range(2) for tag in range(2)
                  for s,rate in detail[base+4*i+2*o+tag] if s<=j)
            raw+=coef*factor(k,d)*(min(v,limit) if b and not i else v)
        for d,coef in mid:
            if coef:
                j=k+d
                h=min(n-j,4*((x+(z if a==1 else y)+3)//4))
                v=sum(rate*successor(o,(1,s,j-s,0,h,int(s<j))) for o,s,rate in poolterms(i,k,d))
                raw+=coef*factor(k,d)*(min(v,limit) if not i else v)
        return raw

    @cache
    def required(i,w):
        raw=0 if b==10 else tail(i,w,0) if isinstance(w,int) else fine(i,w)
        return raw, ceildiv(invoice(i,w)+ceildiv(raw,scale)+12,unit)
    return required,limit


def view(n,b,entries,missing):
    @cache
    def lookup(i,w):
        if not isinstance(w,int):
            w=lift(n,b,w)
        code=entries.get((i,w),0)
        if code:
            return value(code)<<(38*n-151)
        if missing is None:
            return marker
        return missing(i,w)[1]<<(38*n-151)
    return lookup


def rebuild(n):
    frames,bills=inputs(n)
    bounds={int(u):int(h,16) for u,h in re.findall(r'theorem load(\d+) : Load \d+ \d+ (0x[0-9a-f]+)',read('Ready'+str(n)))}
    assert set(bounds)=={16,32,64}
    changes=seen=hits=0
    full=short=None
    for b in range(10,0,-1):
        for u in ([16] if b!=1 else [16,32,64]):
            label='f'+str(b) if b!=1 else 'x'+str(u)
            target,limit=page(n,u,b,bills,short)
            entries={}
            for key,old in frames[label].items():
                raw,v=target(*key)
                assert raw<limit and v<=value(old),(n,u,b,key,raw.bit_length(),limit.bit_length(),v,value(old))
                entries[key]=encode(v)
                changes+=entries[key]!=old
                seen+=1
            direct=view(n,b,entries,None)
            if b==1:
                start,_=page(n,u,0,bills,direct)
                total=0
                for k in range(n+1):
                    raw,v=start(0,(3,k,0,0,0,0))
                    assert raw<marker
                    total+=comb(n,k)*(u-1)**(n-k)*(v<<(38*n-151))
                assert total<=bounds[u],(n,u,total,bounds[u])
                hits+=total==bounds[u]
            else:
                missing,_=page(n,u,b,bills,full,True)
                short=view(n,b,entries,missing)
                full=direct
    return seen,changes,hits


if __name__=='__main__':
    total=0
    for load in map(int,sys.argv[1:] or range(7,29)):
        seen,changes,hits=rebuild(load)
        print(load,seen,changes,hits,flush=True)
        assert changes==0 and hits==3
        total+=seen
    if not sys.argv[1:]:
        assert total==302318
