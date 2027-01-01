"""Check parallel ceiling division against scalar references and inverse intervals."""
from ast import literal_eval
from hashlib import sha256, sha1
from math import comb, perm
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


def inputs(root,blobs):
    def definition(name,marker):
        src = (root/'src'/(name+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(src)+src).hexdigest() == blobs[name]
        return literal_eval(src.decode().split(marker)[1].split('\n\n')[0].strip())
    gaps = definition('Uniform2752RetainedFrontGaps','def gapTab : List (List Nat) :=')
    assert len(gaps)==102 and all(g==sorted(set(g)) for g in gaps)
    bins = [definition(f'Uniform2752InteriorBandSieveBinsData{i}','def rows : Rows :=')
            for i in range(30)]
    return gaps,bins


def levels(r,i,m,e,g):
    c = 4*g-289//4-4*e
    if (m <= 5 and g <= 36) or c > 8*(29-m):
        return None
    k,d,a,b = 0,max(1,104*g),perm(r,m),2048**m
    while 8*k < c and m+k < 29:
        x,y = (r-m-k)*12*g,2048*(c-8*k)
        if y*d <= x*max(d,(k+1)*1024):
            break
        k,a,b = k+1,a*x,b*y
    top = max(0,7-i)
    values = [0]*(top+1)
    for j in range(k+1):
        n = (a<<224)*comb(i+j,j)*perm(k,j)*1024**j
        den = b*d**j
        idx = min(j,top)
        values[idx] = max(values[idx],(n+den-1)//den)
    return values


def walk(r,i,gaps,bins):
    length = 8-min(i,7)
    out = [0]*(21*length)
    word = 0
    seen = set()
    for m,e,rows in bins[i]:
        assert (m,e) not in seen
        seen.add((m,e))
        if m > 29 or m < i:
            continue
        profiles = {g:v for g in gaps[3*m+e] if (v:=levels(r,i,m,e,g)) is not None}
        if not profiles:
            continue
        assert [low for low,_ in rows] == sorted({low for low,_ in rows},reverse=True)
        remain = list(profiles)
        zeros = [0]*length
        best = zeros
        for low,cols in rows:
            if i == 0:
                best = profiles.get(low,zeros)
            else:
                while remain and low <= remain[-1]:
                    best = list(map(max,best,profiles[remain.pop()]))
            assert len(dict(cols)) == len(cols) and all(0<=c<21 for c,v in cols)
            word += packed(best,288*21)*sum(v<<(288*c) for c,v in cols)
            for j,z in enumerate(best):
                for c,v in cols:
                    out[21*j+c] += z*v
    assert max(out) < 2**287 and word == packed(out,288)
    return word,out


def check(root):
    for w in range(1,5):
        for d in range(1,(1<<w)+1):
            for p in range(1<<(4*w)):
                trial(p,w,2,d)
    data = (root/'front.tsv').read_bytes()
    assert sha256(data).hexdigest() == '363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    blobs = {r[0]:r[1] for r in map(str.split,data.decode().splitlines())}
    b = 1<<288
    gaps,bins = inputs(root,blobs)
    exact = sha256()
    corrected = exact_divisions = largest = 0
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
            word,xs = walk(r,i,gaps,bins)
            exact.update(word.to_bytes(168*36,'little'))
            assert trial(word,288,n,d) == got,(r,i)
            a = (b+d-1)//d
            corrected += sum(x > d*((x*a)>>288) for x in xs)
            exact_divisions += sum(x>0 and x%d==0 for x in xs)
            largest = max(largest,max(xs).bit_length())
            result += got << (288*offset)
            totals[0] += size
            totals[1] += n
            totals[2] += sum(bool(y) for y in terms)
        tab = literal_eval(src.decode().split('def mainTab :')[1].split('\n\n')[0].split(' := ')[1])
        assert len(tab)==168 and all(0 <= x < b for x in tab)
        assert result == packed(tab,288)
        digest.update(result.to_bytes(168*36,'little'))
    print(corrected,exact_divisions,largest,exact.hexdigest())
    print(*totals,digest.hexdigest())


if __name__ == '__main__':
    check(Path(sys.argv[1]))
