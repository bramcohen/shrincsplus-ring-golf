"""Exact reflected block-choice graph for scalar area bills."""
from pathlib import Path
from hashlib import sha256
from itertools import accumulate
from functools import cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaStride2752 import s,bill,counts,cost

@cache
def prefix(L):
    return [0]+list(accumulate(2*(20+3*(a[1]+b[1]))
            for a,b in zip(counts(L-1),counts(L))))

def graph(L,d,left,right):
    n=2049-L
    w=2*d
    k=(n+w-1)//w
    order=[(k-1-i//2 if i%2==0 else i//2) for i in range(k)]
    pos={g:i for i,g in enumerate(order)}
    price=[[0]*9 for i in order]
    for y in range(n):
        z=n-1-y
        i,j=pos[y//w],pos[z//w]
        assert abs(i-j)<=1
        for a in range(3):
            for b in range(3):
                price[max(i,j)][3*a+b]+=left[a if i<j else b][y]*right[a if j<i else b][z]
    P=prefix(L)
    gain=[[0,P[i*w+d] if i*w+d<n else 0,
           -sum(P[j] for j in (i*w+d//2,i*w+3*d//2) if j<n)] for i in order]
    for t,width in enumerate((d,w,d//2)):
        assert sum(g[t] for g in gain)==cost(L,d)-cost(L,width)
    return price,gain,order

def solve(price,gain,order,num,den):
    dp=[(0,0,0,0)]*3
    for p,g,i in zip(price,gain,order):
        dp=[min((score+den*p[3*a+b]-num*g[b],z+p[3*a+b],neg-g[b],mask+(b<<(2*i)))
                for a,(score,z,neg,mask) in enumerate(dp)) for b in range(3)]
    _,z,neg,mask=min(dp)
    return z,-neg,mask

def scan(L,d,left,right,base):
    p,g,o=graph(L,d,left,right)
    assert sum(row[0] for row in p)==base
    def sample(num,den):
        z,saved,mask=solve(p,g,o,num,den)
        def choice(y):
            return (mask>>(2*(y//(2*d))))&3
        assert z==sum(left[choice(y)][y]*right[choice(r)][r]
                      for y,r in enumerate(reversed(range(len(left[0])))))
        return z,saved,mask
    lo=sample(0,1)
    hi=sample(1,0)
    assert lo[0]<=base
    yield base,0,0
    yield lo
    yield hi
    while hi[0]>base and lo[1]<hi[1]:
        trial=sample(hi[0]-lo[0],hi[1]-lo[1])
        if trial[1] in (lo[1],hi[1]):
            break
        assert lo[1]<trial[1]<hi[1]
        yield trial
        if trial[0]<=base:
            lo=trial
        else:
            hi=trial

def main():
    assert __debug__
    digest=sha256()
    for lane in s.lanes():
        L=lane['L']
        den=lane['x'][1]
        d=s.block(L)
        left,right=[],[]
        def emit(l,r):
            left.append(l)
            right.append(r)
        _,base=bill(L,den,d,emit)
        digest.update(f"{L} {lane['tag']} {base}\n".encode())
        _,double=bill(L,den,2*d,emit)
        _,half=bill(L,den,d//2,emit)
        data=list(scan(L,d,left,right,base))
        best=max((v,-z,m) for z,v,m in data if z<=base)
        print(L,den,base,double,best[0],-best[1],hex(best[2]),flush=True)
    assert digest.hexdigest()=="a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1"
    print(digest.hexdigest())
if __name__=='__main__':
    main()
