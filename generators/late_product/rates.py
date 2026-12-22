"""Generate packed rate rows directly from Alias29Alphabet."""
import collections
import functools
import itertools
import pathlib
import re
import sys

SRC = pathlib.Path(__file__).resolve().parents[2] / "src"


@functools.cache
def fields(b):
    word = ("top", "second", "middle", "last")[b]
    r = (255,255,1445,2025)[b]
    n = (8,7,9,8)[b]
    src = (SRC / "Alias29Alphabet.lean").read_text()
    packed = int(re.search(rf"def {word} : Nat := (0x[0-9a-f]+)", src)[1], 16)
    hist = collections.Counter(tuple((packed >> (16*j+4*i)) & 15 for i in range(4)) for j in range(r))
    mass = collections.Counter()
    for row, count in hist.items():
        for x in itertools.product(*[(a,n) for a in row]):
            mass[x] += count

    @functools.cache
    def cnt(*args):
        return sum(f for v,f in hist.items() if all(a < c for a,c in zip(v,args)))

    out = []
    for (x,y,z,w),f in mass.items():
        A,B,C,D = [int(t==n) for t in (x,y,z,w)]
        center = 8*A*r + 4*B*cnt(x,n,n,n)+2*C*cnt(x,y,n,n)+D*cnt(x,y,z,n), cnt(x,y,z,w)
        offer = [(16*A*r+8*B*r+4*C*cnt(n,y,n,n)+2*D*cnt(n,y,z,n),2*cnt(n,y,z,w),32*cnt(x,n,n,n)),
                 (16*B*r+8*C*r+4*D*cnt(n,n,z,n),4*cnt(n,n,z,w),32*cnt(n,y,n,n)),
                 (16*C*r+8*D*r,8*cnt(n,n,n,w),32*cnt(n,n,z,n)),
                 (16*D*r,16*r,32*cnt(n,n,n,w))]
        out.append((f,(A,B,C,D),center,offer))
    return r,out


@functools.cache
def pieces(u,b,i,o,t):
    start = (4,{16:3,32:2,64:1}[u],0,0)[b]
    r, points = fields(b)
    result = collections.Counter()
    for a,c,h in itertools.product(range(2),repeat=3):
        m = i,a,c,h
        if any(m[:start]) or any(m)!=(t==2):
            continue
        for v in ([1] if t==0 else [0,1] if t==1 else [0]):
            for count,flags,center,offer in points:
                sign = count
                for want,top in zip((a,c,h,o),flags):
                    if want and top:
                        sign=0
                    if not want and not top:
                        sign=-sign
                if not sign: continue
                pay = [(x+(0 if v else z),y) if j>=start else (0,0) for j,(x,y,z) in enumerate(offer)]
                low,high = (tuple(map(sum,zip(*pay[j:j+2]))) for j in (0,2))
                extra = tuple((16*r+x,y) for j,(x,y) in enumerate(pay) if m[j])
                amp = 16*(64*r)**sum(m) * (4 if t==0 else (2 if not v else -2) if t==1 else 1)
                result[center,low,high,2*(i+a),2*(c+h),extra] += sign*amp
    return [(k,v) for k,v in result.items() if v]


def slab(n,u,b,e,l,i,o,t):
    L=n-e-l
    terms = []
    for (center,low,high,de,dl,extra),coef in pieces(u,b,i,o,t):
        if de>e or dl>l: continue
        for j in range(de): coef*=e-j
        for j in range(dl): coef*=l-j
        terms.append((coef,center,low,high,e-de,l-dl,extra))

    def matrix(R,T):
        weights=collections.Counter()
        for coef,(a,b1),(x,y),(v,w),p,q,extra in terms:
            cost=coef*(x+y*R)**p*(v+w*R)**q
            for j,k in extra: cost*=j+k*R
            if cost: weights[a+b1*R]+=cost
        result = 0
        for k in reversed(range(L+1)):
            result = result*T + sum(v*z**k for z,v in weights.items() if v)
        return result

    R=matrix(1,1)+1
    assert R>=1
    Z=matrix(R,R**(n+1)) if R>1 else 0
    assert Z>=0
    return R,Z


if __name__=='__main__':
    for b in range(3):
        R,Z=slab(3,16,b,0,0,0,0,0)
        print(b,hex(R),hex(Z))
