"""Check parallel ceiling division against scalar references and inverse intervals."""
from ast import literal_eval
from hashlib import sha256, sha1
from pathlib import Path
import re
import sys


def packed(xs,w):
    return sum(x << (w*j) for j,x in enumerate(xs))


def parallel(p,w,n,d):
    b = 1 << w
    a = (b+d-1)//d
    mask = packed([b-1]*n,2*w)
    def half(x):
        q = ((x*a) >> w) & mask
        altered = x + mask - d*q
        assert altered >= 0
        return q + ((altered >> w) & mask)
    return half(p & mask) + b*half((p >> w) & mask)


def trial(p,w,n,d):
    got = parallel(p,w,n,d)
    xs = [(p >> (w*t)) % (1<<w) for t in range(2*n)]
    assert got == packed([(x+d-1)//d for x in xs],w)
    return got


def check(root):
    for w in range(1,5):
        for d in range(1,(1<<w)+1):
            for p in range(1<<(4*w)):
                trial(p,w,2,d)
    data = (root/'front.tsv').read_bytes()
    assert sha256(data).hexdigest() == '363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    blobs = {r[0]:r[1] for r in map(str.split,data.decode().splitlines())}
    b = 1<<288
    digest = sha256()
    totals = [0,0,0]
    for r in [30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66]:
        name = f'Uniform2752RetainedFrontMainR{r}'
        src = (root/'src'/(name+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(src)+src).hexdigest() == blobs[name]
        lit = src.decode().split('def lit :')[1].split('\n\n')[0]
        parts = re.findall(r'^  \| (\d+) => (\[.*\])$',lit,re.M)
        assert len(parts) == 30
        result = 0
        for i,(index,body) in enumerate(parts):
            assert int(index) == i
            d = 91*26**i
            assert 91 <= d <= b
            offset = 21*min(i,7)
            size = 168-offset
            n = (size+1)//2
            terms = [0]*size
            for t,y in literal_eval(body):
                assert offset <= t < 168 and terms[t-offset] == 0 and 0 < y
                terms[t-offset] = y
            edges = [0,1,d-1,d,d+1,b-1,b-d,b//d*d-1,(b-1)//d*d]
            trial(packed([edges[t%len(edges)] for t in range(2*n)],288),288,n,d)
            for right in (False,True):
                xs = [y*d if right else (y-1)*d+1 if y else 0 for y in terms]
                assert max(xs) < b
                p = packed(xs,288)
                got = trial(p,288,n,d)
                assert got == packed(terms,288)
            result += got << (288*offset)
            totals[0] += size
            totals[1] += n
            totals[2] += sum(bool(y) for y in terms)
        tab = literal_eval(src.decode().split('def mainTab :')[1].split('\n\n')[0].split(' := ')[1])
        assert len(tab)==168 and all(0 <= x < b for x in tab)
        assert result == packed(tab,288)
        digest.update(result.to_bytes(168*36,'little'))
    print(*totals,digest.hexdigest())


if __name__ == '__main__':
    check(Path(sys.argv[1]))
