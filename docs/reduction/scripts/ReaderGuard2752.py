"""Exact 49-lane guard arithmetic against WorkerThreeColumns, no external data."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C

W = 544
ONES = sum(1 << (W*i) for i in range(49))
MASK = (1<<42)-1


@cache
def counts(h,w,f):
    a,b,c,d,e = 1,0,0,0,0
    for p in [40]*h+[10]*w+[5]*f:
        t = 1664-p
        a,b,c,d,e = t*a,p*a+t*b,p*b+t*c,p*c+t*d,p*d+1664*e
    return a,b,c,d,e


@cache
def masks(bits):
    pos = [W*i for i in range(49)]
    steps = []
    for j in range(6):
        dist = (W-bits)<<j
        lo = sum(MASK << p for i,p in enumerate(pos) if not i>>j&1)
        hi = sum(MASK << p for i,p in enumerate(pos) if i>>j&1)
        steps.append((lo,hi,dist))
        pos = [p-dist if i>>j&1 else p for i,p in enumerate(pos)]
        assert all(y-x >= bits for x,y in zip(pos,pos[1:]))
    assert pos == [bits*i for i in range(49)]
    return steps


@cache
def params(n):
    d = 13**n
    s = 204+7*n
    return (((d<<s)-1)*ONES,s,((1<<142)-1)*ONES,C.ceildiv(1<<256,d))


def packed(fees,h,w,f):
    bias,s,mask,inv = params(h+w+f)
    x = bias + sum(a*b for a,b in zip(counts(h,w,f),fees))
    y = ((x>>s)&mask)*inv
    assert max(x,y).bit_length() <= W*49
    return (y>>256)&(ONES*MASK)


def main():
    text = C.page('CellCommon')
    base = C.Q(*(int(re.search(r'guardBase1'+k+r' : ℕ := (\d+)',text)[1]) for k in ('Num','Den')))
    g = C.guard_inputs(text)
    digest = sha256()
    total = lanes = largest = 0
    for q in range(9,28):
        for k,rows in enumerate(C.guard_fees(q,*g,base)):
            assert len(rows)==49 and all(len(row)==5 and max(row)<1<<245 for row in rows)
            fees = [sum(v << (W*i) for i,v in enumerate(col)) for col in zip(*rows)]
            for d in range(10-k):
                for h in range(10-k-d):
                    for w in range(10-k-d-h):
                        f = q-k-d-h-w
                        n = h+w+f
                        a = C.arrivals(h,w,f)
                        assert a == tuple(x*48**n for x in counts(h,w,f))
                        den = 79872**n<<204
                        vec = [C.ceildiv(sum(x*v for x,v in zip(a,row)),den) for row in rows]
                        assert vec == sorted(vec,reverse=True) and vec[0] < 1<<42
                        z = packed(fees,h,w,f)
                        assert z == sum(x << (W*i) for i,x in enumerate(vec))
                        for bits in (142,144):
                            out = z
                            for lo,hi,shift in masks(bits):
                                out = (out&lo) + ((out&hi)>>shift)
                            assert out == sum(x << (bits*i) for i,x in enumerate(vec))
                        total += 1
                        lanes += 49
                        largest = max(largest,vec[0].bit_length())
                        digest.update((' '.join(map(str,(q,k,d,h,w,*vec)))+'\n').encode())
    print(total,lanes,largest,counts.cache_info().currsize,digest.hexdigest())


if __name__=='__main__':
    main()


def bench():
    from time import process_time
    text = C.page('CellCommon')
    base = C.Q(*(int(re.search(r'guardBase1'+k+r' : ℕ := (\d+)',text)[1]) for k in ('Num','Den')))
    g = C.guard_inputs(text)
    work = []
    for q in range(9,28):
        for k,rows in enumerate(C.guard_fees(q,*g,base)):
            cases = [(h,w,q-k-d-h-w) for d in range(10-k)
                     for h in range(10-k-d) for w in range(10-k-d-h)]
            work.append((rows,cases))
    for fast in (False, True, True, False):
        C.arrivals.cache_clear()
        counts.cache_clear()
        masks.cache_clear()
        params.cache_clear()
        start = process_time()
        result = 0
        for rows,cases in work:
            if fast:
                fees = [sum(v << (W*i) for i,v in enumerate(col)) for col in zip(*rows)]
            for h,w,f in cases:
                if fast:
                    out = packed(fees,h,w,f)
                    for lo,hi,shift in masks(142):
                        out = (out&lo) + ((out&hi)>>shift)
                else:
                    a = C.arrivals(h,w,f)
                    den = 79872**(h+w+f)<<204
                    vec = [C.ceildiv(sum(x*v for x,v in zip(a,row)),den) for row in rows]
                    out = sum(v << (142*i) for i,v in enumerate(vec))
                result += out
        print('packed' if fast else 'scalar',round(process_time()-start,4),result%1000000007)


if __name__=='__main__' and '--bench' in sys.argv:
    bench()
