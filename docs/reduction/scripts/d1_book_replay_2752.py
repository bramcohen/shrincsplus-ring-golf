"""Check the D1 price book with packed integer shifts and an endpoint sweep."""
from functools import cache
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'tools'))
import d1_tariffs as tariffs
from incomplete_mixed_batch import balanced


@cache
def ones(w, n):
    return ((1 << (w*n))-1)//((1 << w)-1)


def rate(L, c, j, h, x):
    """Compute a single distance digit before packing the rate planes."""
    residue = (3074-x) % 2049
    cost = 0
    for i in range(h):
        if j <= i:
            return cost+c
        span = 1 << (11-j+i)
        width = (L << i)+1
        a = (residue-span) % 2049
        hits = min(max(0, width-a), span)+min(max(0, a+span-2049), width)
        take = min(c, hits)
        cost += take << (j-i)
        c -= take
        if not c:
            break
        residue = (2*residue+1024) % 2049
    return cost


def start(b):
    return max(0, b-2*(b & -b))


def div(a, b):
    return (a+b-1)//b


def replay(L, p, caps, bits, age=None):
    """Age None selects a scalar batch. Mixed jobs have one cap and four flags."""
    mixed = age is not None
    h = 10-(L-1).bit_length()
    stop = 2048-L
    n = stop+1
    t = 4 if mixed else max(2, len(caps))
    work = bits+2
    w = 128 if mixed else ((work+39+7)//8)*8
    stride = t*w
    top = max(caps).bit_length()
    unit = (1 << bits)*(1 if mixed else ones(w,t))
    full = ones(w,n*t)
    mask = (1 << work)-1
    move1 = ones(stride,n)*((1 << 128)-1)*(1+(1 << 256))
    move2 = ones(stride,n)*((1 << 256)-1)

    def prefix(b):
        return full >> (stride*b)

    @cache
    def planes(j):
        bank = 0
        for x in reversed(range(n)):
            lane = sum(rate(L,c,j,h,x) << (k*w) for k,c in enumerate(caps))
            bank = (bank << stride) + (lane*ones(w,4) if mixed else lane)
        return [(((bank >> i) & full)*mask, i)
                for i in range(max(0, j+1-h), j+top)]

    def cost(b, v):
        r = b & -b
        j = 11-r.bit_length()
        if mixed and j < age:
            return 0
        x = b//(2*r)
        d = min(x,1024-x)
        den = max(24, 1 << (2*d+1).bit_length())
        weighted = sum((v & m) << i for m,i in planes(j))
        if mixed:
            z = div(p << 23,1000)*v+(weighted << 12)
            mark = 0
            if j == 10 and d < 512:
                z1 = (z & move1) << 128 if x < 512 else (z & move2) << 256
                mark = div(1000 << 17,p*den)*z1
            z = (z << 17)+mark
            shift = 40
        else:
            a,b0 = p,1000
            if j == 10 and d < 512:
                a,b0 = p*den+1000,1000*den
            elif j < 10 and x in (0,1 << j):
                a,b0 = p*max(r,24),1000*r
            shift = 29
            z = div(a << shift,b0)*v+div(1000*a << shift,b0*2048*p)*weighted
        o = prefix(b)
        return ((z+o*((1 << shift)-1)) >> shift) & (o*((1 << (work+10))-1))

    def run(gap):
        # Keep all live breakpoints. The kernel checks use compacted frames.
        live = []
        row = []
        boundary = 0
        def collect(r, lo, endpoints):
            for y, prices in endpoints:
                if start(y) < lo:
                    break
                a = next(v for x,v in prices if x <= r+gap)
                yield start(y),a << ((y-r)*stride)
        for r in reversed(range(stop)):
            b = r+1
            v = unit
            prices = []
            for x,z in row:
                prices.append((x,cost(b,v)))
                v += z
            prices.append((0,cost(b,v)))
            live = [(y,z) for y,z in live if start(y) <= r+gap]
            # Stable order puts the newly inserted endpoint first on a tie.
            live.insert(0,(b,prices))
            live.sort(key=lambda a: -start(a[0]))
            row = list(collect(r,0 if r == 0 else max(gap,start(r))+1, live))
            total = unit+sum(z for x,z in row)
            assert (total & (prefix(r)*mask)) == total
            if mixed and r >= 2 and r & (r-1) == 0 and r <= 1024 >> age:
                v = unit+sum(z for x,z in row if gap+1 <= x)
                f = div(p*max(r,24) << 23,1000*r)
                o = prefix(r)
                z = ((f*v+o*((1 << 23)-1)) >> 23) & (o*((1 << 88)-1))
                boundary += z << (stride*r)
        if mixed:
            assert max(total,boundary).bit_length() <= n*stride
            return total,boundary
        rest = [(y,a) for y,a in live if y != 1024]
        return total,unit+sum(z for x,z in collect(0,0,rest))

    left,right = run(L-1),run(L)
    isolate = ones(stride,n)*((1 << w)-1)
    def pair(i,j,a,b):
        x,y = (a >> (w*i)) & isolate, (b >> (w*j)) & isolate
        return ((x*y) >> (stride*stop)) & ((1 << stride)-1)
    if mixed:
        return [sum(pair(i%4,j%4,left[i//4],right[j//4]) for i in range(8)
                    for j in range(8) if balanced(i,j))]
    return [pair(k,k,a,b) for k in range(len(caps)) for a,b in zip(left,right)]


def check():
    jobs = []
    plain = {}
    for line in tariffs.PLAIN.splitlines():
        *key,total = map(int,line.split())
        plain[tuple(key)] = total
    for l,p,bits,caps in tariffs.SCALAR:
        target = [plain.pop((l,m,c,p,bits)) for c in caps for m in (0,1)]
        jobs.append(((l,p,caps,bits),target))
    assert not plain
    for line in tariffs.MIXED.splitlines():
        l,m,c,p,total = map(int,line.split())
        jobs.append(((l,p,[c],76,m),[total]))
    assert len(jobs) == 49 and sum(len(v) for _, v in jobs) == 66
    for i in map(int,sys.argv[1:] or range(len(jobs))):
        assert 0 <= i < len(jobs)
        args,target = jobs[i]
        then = time.process_time()
        got = replay(*args)
        assert got == target,(i,args,got,target)
        print(i,args,'ok',round(time.process_time()-then,2),flush=True)
        ones.cache_clear()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
