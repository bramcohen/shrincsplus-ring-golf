"""Exact natural-number audit of the piecewise root check at 339386afd."""
import subprocess
raw=subprocess.check_output(["git","show","339386afd:data/ht3-allowance.txt"],text=True)
tables={}
for line in raw.splitlines():
    if not line:continue
    if line[0].isalpha():
        name,*_=line.split()
        tables[name]=[]
    else:
        u,b,a=map(int,line.split())
        tables[name].append((u,b))
W,E=tables["west"],tables["east"]
S=2**64
once=18447779266371635117
modulus=524288
N=7183
def up(x,y):return x*y//S+1
def power(k,x,n):
    if not k:return S
    r=power(k-1,up(x,x),n//2)
    return r if n%2==0 else up(x,r)
def tail(i):
    return power(13,(modulus**2+i**2)*S//(modulus*(modulus+i))+1,i)
def price(p,i):return p[0]+p[1]*i
def best(t,i):return min(range(len(t)),key=lambda j:price(t[j],i))
def row(i,r):
    return r*min(price(p,i) for p in W)*min(price(p,i) for p in E)
cuts=[]
for i in range(1,N+1):
    key=best(W,i),best(E,i)
    if not cuts or key!=cuts[-1][1] or i-cuts[-1][0]>=256:
        cuts.append((i,key))
r=S
w=row(0,r)
total=w*S
test=total
length=[]
for (a,(j,k)),(end,_) in zip(cuts,cuts[1:]+[(N+1,None)]):
    b=end-1
    assert all(price(t[h],i)==min(price(p,i) for p in t) for t,h in ((W,j),(E,k)) for i in (a,b))
    subtotal=0
    length.append(b-a+1)
    for i in range(a,b+1):
        r=up(r,once)
        v=r*price(W[j],i)*price(E[k],i)
        assert v==row(i,r) and v>=w
        subtotal+=(v-w)*tail(i-1)
        total+=(row(i,r)-w)*tail(i-1)
        w=v
    test+=subtotal
limit=18661225086720000000*27403783157529346291*S**2
assert test==total<=limit
print("sheets",len(W),len(E),"segments",len(cuts),max(length))
print("prices",N*(len(W)+len(E)),2*N+2*len(cuts)*(len(W)+len(E)))
print("root",total,"slack",limit-total)
