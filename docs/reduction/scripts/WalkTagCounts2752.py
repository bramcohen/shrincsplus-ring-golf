"""Count projected post-step keys, per mode, before removing unreachable keys."""
from math import comb


def tags(n,p,h,hot=False):
    if not n:
        return 1
    if p < 0 or p == 0 and hot:
        return 4
    if n < h or p == 0:
        return 3 if n == 1 else 4
    return [4,3,2,2,1][p]


def count(q,p,h,last):
    r=0
    for x in range(q+1):
        for y in range(q-x+1):
            for z in range(q-x-y+1):
                r+=(q-x-y-z+1)*tags(x,p,h,last)*tags(y,p,h)*tags(z,p,h)
    return r


for p,h in [(-1,1),(0,1),(1,1),(2,1),(3,1),(4,1),(4,3),(4,5)]:
    ordinary=sum(count(q,p,h,False) for q in range(6,29))
    last=sum(count(q,p,h,True) for q in range(6,29))
    if p == 4 and h == 1:
        assert last==ordinary==comb(33,5)-comb(10,5)
    print(p,h,ordinary,last,5*ordinary+last,count(28,p,h,False))
