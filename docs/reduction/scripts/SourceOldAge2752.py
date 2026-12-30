"""Audit the three positive oldest-age channels against RefinedGate digits."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeWalkExact2752 import refined, unpack, scale


def marks(t, n):
    return ((), (2,), (4, 2), (4,))[t][:n]


def channels(u, b, m, y, ty, w):
    d, num = scale(u, b)
    v = d//2048
    # Radix for the coefficients of S, including all three age marks.
    base = 1 << (16*m+32)
    B, F = 1+v*base, 1+num*base
    rows = [0]*3
    for z in range(m-y+1):
        for a in range(3):
            rows[a] *= F
        for tz in range(4 if z else 1):
            extras = [v*(r-1) for r in marks(tz,z)]
            vals = [1, sum(extras), extras[0]*extras[1] if len(extras)==2 else 0]
            for a in range(min(z,2)+1):
                rows[a] += w[z,tz]*vals[a]*B**(z-a)
    tags = marks(ty,y)
    f = int(4 in tags)
    h = int(2 in tags)
    for a in range(min(2,m-y)+1):
        code = rows[a]*(1+4*v*base)**f
        for i in range(m-y-a+f+1):
            code, coef = divmod(code,base)
            for j in range(y-f+1):
                scale_y = comb(y-f-h,j) + (2*h*comb(y-f-h,j-1) if j else 0)
                yield a, i, j, coef*v**j*scale_y
        assert code == 0


def check():
    digest = sha256()
    count = 0
    for u in [16,32,64]:
        for b in range(1,8):
            for m in range(1,10):
                direct, folded = Counter(), Counter()
                for y in range(m+1):
                    for ty in range(4 if y else 1):
                        w = {(z,t): (1+31*y+37*ty+13*z+47*t)**2 % 239
                             for z in range(m-y+1) for t in range(4 if z else 1)}
                        for (z,t), weight in w.items():
                            p = refined(u,b,m,y,z,ty,t,m,16*m)
                            for e,l,g in unpack(m,m,p,16*m):
                                r = min(y,m-e-l)
                                direct[r,ty if r else 0,e,l] += weight*g
                            count += 1
                        for a,i,j,g in channels(u,b,m,y,ty,w):
                            r = min(y,m-a-i-j)
                            for h in range(i+1):
                                folded[r,ty if r else 0,a+h,i+j-h] += comb(i,h)*g
                assert direct == +folded
                digest.update(repr(sorted(direct.items())).encode("ascii"))
                refined.cache_clear()
    print(count,digest.hexdigest())


if __name__ == "__main__":
    check()
