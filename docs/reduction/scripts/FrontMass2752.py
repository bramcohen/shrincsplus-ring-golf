"""Check the aggregate-only retained front bound in exact integers."""
from ast import literal_eval
from hashlib import sha1, sha256
from math import comb, perm
from pathlib import Path
import re
import sys


def masses(root):
    table = (root/'front.tsv').read_bytes()
    assert sha256(table).hexdigest() == '363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    blobs = {r[0]:r[1] for r in map(str.split,table.decode().splitlines())}
    sums = [0]*34
    packed = 0
    for z in range(7):
        name = f'Uniform2752InteriorBandSieveAggData{z}'
        data = (root/'src'/(name+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == blobs[name]
        rows = re.findall(r'^def d([0-2][0-2]) .* := (.*)$',data.decode(),re.M)
        assert sorted(n for n,_ in rows) == [f'{h}{e}' for h in range(3) for e in range(3)]
        for _,rhs in rows:
            prev = 4386
            for k,v in literal_eval(rhs):
                assert 0 <= k < prev and 0 < v < 2**50
                prev = k
                sums[k//129] += v
                packed += v << (72*k)
    b = 1 << 72
    for m,s in enumerate(sums):
        assert s < b-1
        assert ((packed >> (72*129*m)) % b**129) % (b-1) == s
    return sums


def budget(i,sums):
    total = 0
    for m in range(i,30):
        n = 2**224 * perm(66,m) * comb(i+29-m,i)
        d = 2048**m
        total += ((n+d-1)//d) * sums[m-i] * 109**i
    return total


if __name__ == '__main__':
    sums = masses(Path(sys.argv[1]))
    for i in range(30):
        v = budget(i,sums)
        assert 0 < v < 2**287
        print(i,sums[i],v,v.bit_length())
