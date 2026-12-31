"""Check the per-field cap in the frozen sparse bin tables."""
from hashlib import sha256, sha1
from pathlib import Path
import ast
import sys


def maxima(data):
    rows = {}
    rhs = data.decode().split('def rows : Rows := ',1)[1].split('\n\n',1)[0]
    for m,e,parts in ast.literal_eval(rhs):
        assert (m,e) not in rows and 0 <= m < 34 and 0 <= e < 3
        values = [v for low,cols in parts for col,v in cols]
        assert all(type(v) is int and v>=0 for v in values)
        rows[m,e] = max(values,default=0)
    return rows


def main(root):
    manifest = (root/'front.tsv').read_bytes()
    assert sha256(manifest).hexdigest()=='363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    blobs = {r[0]:r[1] for r in map(str.split,manifest.decode().splitlines())}
    for i in range(30):
        n = f'Uniform2752InteriorBandSieveBinsData{i}'
        data = (root/'src'/(n+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==blobs[n]
        table = maxima(data)
        def bound(d):
            return sum(129*table.get((m,e),0)*((2**253+d**m-1)//d**m)
                       for m in range(i,30) for e in range(3))
        b = bound(31)
        assert 0 < b < 2**320
        print(i,len(table),b,b.bit_length(),bound(30).bit_length())


if __name__=='__main__':
    main(Path(sys.argv[1]))
