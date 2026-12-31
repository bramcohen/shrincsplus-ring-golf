"""Separate left and right spacing by interleaving reflected area groups."""
from pathlib import Path
from hashlib import sha256
from itertools import accumulate
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaMerge2752 import s,bill,counts,cost,solve

def scan(L,d,left,right,base):
    n=2049-L
    w=2*d
    k=(n+w-1)//w
    order=[v for i in range(k) for v in (2*(k-1-i)+1,2*i)]
    pos={v:i for i,v in enumerate(order)}
    price=[[0]*9 for _ in order]
    for y in range(n):
        z=n-1-y
        i,j=pos[2*(y//w)],pos[2*(z//w)+1]
        assert abs(i-j)==1
        for a in range(3):
            for b in range(3):
                price[max(i,j)][3*a+b]+=left[a if i<j else b][y]*right[a if j<i else b][z]
    assert sum(row[0] for row in price)==base
    P=[[0]+list(accumulate(2*(10+3*r) for _,r,_ in counts(g))) for g in (L-1,L)]
    gain=[]
    for v in order:
        i,side=divmod(v,2)
        pre=P[side]
        gain.append([0,pre[i*w+d] if i*w+d<n else 0,
                     -sum(pre[j] for j in (i*w+d//2,i*w+3*d//2) if j<n)])
    for t,width in enumerate((d,w,d//2)):
        assert sum(g[t] for g in gain)==cost(L,d)-cost(L,width)
    def sample(num,den):
        z,saved,mask=solve(price,gain,order,num,den)
        def choice(y,b):
            return (mask>>(2*(2*(y//w)+b)))&3
        assert z==sum(left[choice(y,0)][y]*right[choice(n-1-y,1)][n-1-y] for y in range(n))
        assert saved==sum(g[(mask>>(2*i))&3] for g,i in zip(gain,order))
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
