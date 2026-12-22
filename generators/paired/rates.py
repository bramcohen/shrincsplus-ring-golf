"""Exact integer rows and backward recurrence for paired tables."""
from functools import cache
from math import comb, perm
from pathlib import Path
import re
import sys

P = Path(sys.argv[1])
S=2**192
T=[0,0,1,2,1,2,1,2,2]
N=[0,1,1,1,2,2,3,3,4]
def up(a,b):return (a+b-1)//b
def code(n,t):
 if not n:return 0
 if n==1:return 1+t
 if n>=4:return 8
 return 2*n+max(1,t)-1
K={}
for row in open(P/'pairs.txt'):
 block,k,j,t,i,out,tag,den,*v=map(int,row.split())
 key=block,k,j,t
 if key not in K:K[key]=den,{}
 assert K[key][0]==den
 K[key][1][i,out,tag]=tuple(v)

cells = {(int(k), int(r)): (int(a), int(b)) for k, r, b, a in
         re.findall(r'\| (\d+),(\d+) => if i then (\d+) else (\d+)',
                    (Path(__file__).resolve().parents[2]/'src/Alias29ContactsPairCapCodes.lean').read_text())}
assert len(cells) == 16
quote=2080800*1020**3*6120**3
def cond(k,r):
 return (quote,quote) if k>=4 or r>=4 else cells[k,r]
@cache
def guard(k,s,n,m,o):
 if k>=4:return 1,1,1
 h=[1,0,0,0,0]
 for a in [1]*s+[4]*n+[8]*m+[16]*o:
  y=6*a
  h[4]=h[4]*2048+h[3]*y
  for i in range(3,0,-1):h[i]=h[i]*(2048-y)+h[i-1]*y
  h[0]*=2048-y
 return sum(w*cond(k,i)[0]for i,w in enumerate(h)),sum(w*cond(k,i)[1]for i,w in enumerate(h)),quote*2048**(s+n+m+o)
@cache
def terminal(k,spare,z,tag,outer,broad=False):
 # offsite pair-rate units 2 per ordinary, 4 per alias, 8 per outer.
 m=min(tag,z)
 p,q,h=guard(k,spare,z-m,m,outer)
 o=int(tag==2)
 rates=[1]*spare+[2]*(z-m)+[4]*(m-o)+[8]*(o+outer)
 fee=sum(rates)**2-sum(a*a for a in rates)
 if broad:fee=64*z*(z-1)
 return 0,up(p*S,h),up(q*S*fee,h*2048**2)
@cache
def final(q,k,x,y,z):
 r=q-k-N[x]-N[y]-N[z]
 if r<0:return (0,0,0)
 m=N[z]
 if m==4:m+=r;r=0
 return terminal(k,r,m,T[z],int(T[y]==2))
def full(b,k,j,l,mix=False):
 # mix computes sum_e C(d,e)K(e,d-e) for universal rows.
 d=j+l;A=k+d;r=8*A+64;X=1<<r
 first=max(0,4-b)
 tab={}
 for flag in range(2):
  for mask in range(0,16 if flag else 1,1<<first):
   h=2*(mask&3).bit_count();a=2*(mask>>2).bit_count()
   if d<h+a or (not mix and (j<h or l<a)):continue
   for f in ([0,2] if mask else [2*flag]):
    u=v=0;P=1
    for i in range(first,4):
     s=2<<i
     c=(2+f)*16-s+s*X
     if i<2:u+=c
     else:v+=c
     if mask>>i&1:P*=64*(c+16)
    if mix:P*=perm(d,h+a)*(u+v)**(d-h-a)
    else:P*=perm(j,h)*perm(l,a)*u**(j-h)*v**(l-a)
    t=mask&1,2 if mask else flag
    tab[t]=tab.get(t,0)+P*(1 if mask else 8)
 tab[0,1]=(tab[0,1]-tab[0,0])//2
 result={}
 for (i,tag),p in tab.items():
  if not p:continue
  p*=(15+X)**k
  assert p>=0 and p<X**(A+1)
  v=tuple((p>>(r*j))&(X-1)for j in range(A+1))
  assert sum(v)<X//2
  result[i,0,tag]=result[i,1,tag]=v
 return 8*16**A,result
@cache
def kernel(block,k,j,l):
 if block==5 and k+j+l>=7:return kernel(4,k,j,l)
 if k+j+l<7:return K.get((block,k,j,l),(1,{}))
 return full(min(4,block),k,j,l)
@cache
def mixed(block,k,d):
 if block==5 and k+d>=7:return mixed(4,k,d)
 if k+d>=7:return full(min(4,block),k,d,0,True)
 den,tab=1,{}
 for j in range(d+1):
  g,m=kernel(block,k,j,d-j)
  if not m:continue
  assert den in (1,g)
  den=g
  for t,v in m.items():
   w=tab.setdefault(t,[0]*(k+d+1))
   for a,c in enumerate(v):w[a]+=comb(d,j)*c
 return den,tab
def combine(mat,f):
 den,tab=mat
 a=b=c=0
 for (i,out,tag),v in tab.items():
  for t,w in enumerate(v):
   if not w:continue
   x,y,z=f(t,tag)
   if i:c+=w*(z if out else y)
   else:
    a+=w*(z if out else y if tag==2 else x)
    b+=w*(z if out else y)
 return up(a,den),up(b,den),up(c,den)
@cache
def binRates(n):
 v=[1]
 for i in range(n):
  p=4 if i<2 else 2 if i<4 else 1
  v=[x+p*y for x,y in zip(v+[0],[0]+v)]
 return v
def sumRates(v,den):
 a=b=c=0
 for g,(x,y,z) in v:
  a+=x*g;b+=y*g;c+=z*g
 return up(a,den),up(b,den),up(c,den)
@cache
def dominant(block,d):
    m={}
    for j in range(d+1):
        g,z=kernel(block,0,j,d-j)
        for t,v in z.items():
            if t in m:m[t]=tuple(map(max,v,m[t]))
            else:m[t]=v
    return g,m
@cache
def raised(block,k,d):
    if k==0:return dominant(block,d)
    g,m=raised(block,k-1,d)
    return 16*g,{t:tuple(15*a+b for a,b in zip(v+(0,),(0,)+v))for t,v in m.items()}
def mass_rates(den,J,L,D):
    v=[1]
    for a,b in J:v=[x+(a+b)*y for x,y in zip(v+[0],[0]+v)]
    n=len(J)
    return den**n,[(p*den**(n-d),d,j) for (d,j),p in L.items()],[(v[d]*den**(n-d),d)for d in range(D,n+1)]
def rates(u,b,q,k,x,y,z,D):
 # positive activation polynomial, grouped by band
 r=q-k-N[x]-N[y]-N[z]
 num=[0,u,u,2*u-1,32*u-31][b]if b<=4 else 1
 den=([4096,4096,4096,8192,131072][b]*(u-1))if b<=4 else 4096
 H=den//2048
 J=[(4*H,4*H)]*(T[y]==2)+[(0,2*H)]*(min(N[y],T[y])-(T[y]==2))+[(0,H)]*(N[y]-min(N[y],T[y]))
 J+=[(4*H,H)]*(T[z]==2)+[(2*H,H)]*(min(N[z],T[z])-(T[z]==2))+[(H,H)]*(N[z]-min(N[z],T[z]))
 J+=[(H if N[z]==4 else num,H if max(N[y],N[z])==4 else num)]*r
 # Use explicit truncated polynomial recurrence
 L={(0,0):1}
 for a,c in J:
  V=L.copy()
  for (d,j),v in L.items():
   if d+1>=D:continue
   if a:V[d+1,j+1]=V.get((d+1,j+1),0)+v*a
   if c:V[d+1,j]=V.get((d+1,j),0)+v*c
  L=V
 return den,J,L
def replay_direct(u,q,D=8,mask=None,stop=2,diagonal=False):
 D+=int(q>=26)+int(q>=33)+2*(q>=47)
 stages={}
 H=[terminal(k,0,(q-k if diagonal or q-k!=1 else 0),2 if q-k>=2 else 0,int(k<q),True)for k in range(q+1)]
 W={(k,x,y,z):final(q,k,x,y,z)for k in range(min(q+1,6)) for x in range(9)for y in range(9)for z in range(9)}
 for b in range(10,-1,-1):
  block=0 if b==0 else u.bit_length()-4 if b==1 else 4 if b<8 else 5
  def wide(t,tag):return H[t]
  U=[]
  if b:
   for k in range(q+1):
    n=q-k
    U.append(sumRates(((p*2048**(n-d),combine(mixed(block,k,d),wide)) for d,p in enumerate(binRates(n))),2048**n))
  V={}
  @cache
  def dens(kx,y,z):return mass_rates(*rates(16 if diagonal and b>=2 else u,b,q,kx,0,y,z,D),D)
  for k in range(min(q+1,6) if b else q+1):
   M=q-k
   limit=M if b else 0
   # Diagonal masses use one bound for each total activation count d.
   tail=[(0,0,0)]*D
   for d in range(D,limit+1):
    cost=combine(raised(min(4,block),k,d),wide) if mask is not None else tuple(map(max,zip(*(combine(kernel(block,k,a,d-a),wide)for a in range(d+1)))))
    tail.append(cost)
   for x in range(9 if b else 1):
    n=M-N[x]
    if n<0:continue
    for y in range(9 if b>=2 else 1):
     if N[y]>n:continue
     C={}
     for d in range(min(D,n+1) if b else 1):
      rem=code(min(N[y],n-d),T[y])
      def cont(t,tag):
       if t>=6:return H[t]
       key=(t,code(k+d-t,tag),x,rem)
       if mask is not None and b<10 and key not in mask[b+1]:return H[t]
       return W[key]
      for j in range(d+1):
       C[d,j]=combine(kernel(block,k,j,d-j),cont)
     for z in range(9 if b>=3 else 1):
      if N[z]+N[y]>n:continue
      if mask is not None and (k,x,y,z) not in mask[b]:continue
      divisor,E,big=dens(k+N[x],y,z)
      v=sumRates([(p,C[d,j])for p,d,j in E]+[(p,tail[d])for p,d in big if p],divisor)
      assert v[0]<=v[1]
      V[k,x,y,z]=v
  assert all(a<=b for a,b,c in U)
  W,H=V,U
  stages[b]=W,H
  if b==stop:return stages
