"""Late pooled signed moment pilot using each family's existing tariff."""
from hashlib import sha256
from math import prod,perm
import subprocess
import sys
from collections import Counter
from itertools import product
from pathlib import Path
import re
text=(Path(__file__).resolve().parents[3]/"src/Alias29Alphabet.lean").read_text()
source=(Path(__file__).resolve().parents[3]/"src/LateDirectTables.lean").read_text()
def unpack(part):
    it=iter(re.findall(r'if j < (\d+) then|(0x[0-9a-fA-F]+)',part))
    out=[]
    def tree():
        k,w=next(it)
        if w:
            out.append(int(w,16))
        else:
            tree()
            assert len(out)==int(k)
            tree()
    tree()
    assert not list(it)
    return out
heads,body=map(unpack,source.split('def poolTable : Table where')[1].split('body j :='))
def field(xs,w,j):
    return xs[j//256]>>(w*(j%256)) & ((1<<w)-1)
def price(pos,j):
    h=field(heads,28,pos)
    a=(h>>5)&31
    if not a<=j<a+(h&31):return 0
    x=field(body,21,(h>>10)+j-a)
    q=x>>11
    return x if q<2 else (2048+x%2048)<<(q-1)
checks=0
def compare(name,s,d,i,R,values):
    global checks
    f=4-s if s else (4 if name=="middle" else 5)
    T=R**29
    for o,X in enumerate(values):
        Z=max(0,X)
        for k in range(29-d):
            Z,A=divmod(Z,T)
            p=1740*(f-1)+4*((k+d)*(k+d+1)//2+k)+2*i+o
            for j in range(k+d+1):
                A,r=divmod(A,R)
                assert r<=price(p,j),(f,k,d,i,o,j,r,price(p,j))
                checks+=1
def families():
    for name,n,cap in [("second",255,6),("middle",1445,8),("last",2025,7)]:
        table=int(re.search("def "+name+r" : Nat := (0x[0-9a-fA-F]+)", text)[1],16)
        pts=Counter()
        h=Counter()
        t=cap+1
        for j in range(n):
            digits=[(table >> (16*j+4*k)) & 15 for k in range(4)]
            assert max(digits)<=cap
            pts.update(product(*[(d,t) for d in digits]))
            h[tuple(d+1 for d in digits)]+=1
        for j in range(4):
            for p in product(range(1,t+1),repeat=4):
                h[p]+=h[p[:j]+(p[j]-1,)+p[j+1:]]
        assert h[t,t,t,t]==n
        def center(x,y,z,w):
            return (8*n*(x==t)+4*h[x,t,t,t]*(y==t)+2*h[x,y,t,t]*(z==t)+h[x,y,z,t]*(w==t),h[x,y,z,w])
        def tariff(pt,s,i,d,R,signed,*,inputs=False):
            x,y,z,w=pt
            def offers(v):
                a=0 if v else 32
                return [16*n*(x==t)+a*h[x,t,t,t]+8*n*(y==t)+4*h[t,y,t,t]*(z==t)+
                        2*h[t,y,z,t]*(w==t)+2*h[t,y,z,w]*R,
                        16*n*(y==t)+a*h[t,y,t,t]+8*n*(z==t)+4*h[t,t,z,t]*(w==t)+4*h[t,t,z,w]*R,
                        16*n*(z==t)+a*h[t,t,z,t]+8*n*(w==t)+8*h[t,t,t,w]*R,
                        16*n*(w==t)+a*h[t,t,t,w]+16*n*R]
            a=offers(False)
            p=sum(a[s:])
            q=sum(offers(True)[s:])
            if inputs:return p,q,a
            def coeff(j,r):
                return (0 if j<s else 128*n*(16*n+a[j])) if r else 2
            def sign(j,r):
                return (1 if r else -1) if signed and pt[j]<t else int(not signed or not r)
            z0=sign(3,False)*coeff(0,i)
            if not z0:return 0
            # Fused mask expansion with the four different axis positions.
            rhs=0
            for rest in product(range(2),repeat=3):
                m=2*(i+sum(rest))
                if m>d:continue
                part=prod(sign(j,r)*coeff(j+1,r) for j,r in enumerate(rest))
                if not part:continue
                rhs+=part*(perm(d,m)*p**(d-m) if m else 2*(p**d+q**d))
            return rhs*z0
        assert len(pts)=={'second':1187,'middle':2338,'last':1974}[name]
        yield name,n,t,pts,center,tariff
if __name__=='__main__':
  for name,n,t,pts,center,tariff in families():
    for s in ([3,2,1] if name=='second' else [0]):
        for d in (range(29) if "--all" in sys.argv else (0,7,14,21,28)):
            for i in range(2):
                L=28-d
                R=1+n*tariff((t,t,t,t),s,i,d,1,False)*sum((16*n)**k for k in range(L+1))
                if R==1:
                    assert (i and (s or d<2))
                    compare(name,s,d,i,R,[0,0])
                    continue
                terms=[]
                for pt,c in pts.items():
                    w=c*tariff(pt,s,i,d,R,True)
                    if w:
                        a,b=center(*pt)
                        terms.append(f'{w:x} {a+b*R:x} {int(pt[3]<t)}')
                data=f'{R:x} {L} {len(terms)}\n'+'\n'.join(terms)+'\n'
                run=subprocess.run([sys.argv[1]],input=data.encode(),capture_output=True,check=True)
                _,outside,inside=run.stdout.split()
                a,b=int(outside,16),int(inside,16)
                compare(name,s,d,i,R,[a+b,-b])
                print(name,s,d,i,len(terms),R.bit_length(),sha256(run.stdout).hexdigest(),flush=True)
                print(name,s,d,i,run.stderr.decode().strip(),file=sys.stderr,flush=True)
  print("comparisons",checks,file=sys.stderr)
