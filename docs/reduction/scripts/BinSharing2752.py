"""Count possible aggregate reuse under three evaluation scopes."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256, sha1
from pathlib import Path
from statistics import median
import re
import sys


def inputs(root):
    manifest = (root/'front.tsv').read_bytes()
    assert sha256(manifest).hexdigest() == '363c4db31996a2de26b2382722207552e53ed8a3d51a391ad999f39b8a869b88'
    blobs = {r[0]:r[1] for r in map(str.split,manifest.decode().splitlines())}
    counts = {}
    last = {}
    keys = set()
    for z in range(7):
        n = f'Uniform2752InteriorBandSieveAggData{z}'
        data = (root/'src'/(n+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == blobs[n]
        for h,e,rhs in re.findall(r'^def d([0-2])([0-2]) .* := (.*)$',data.decode(),re.M):
            pair = int(e),7*int(h)+z
            assert pair not in counts
            rows = literal_eval(rhs)
            counts[pair] = len(rows)
            prev = 4386
            for k,v in rows:
                assert 0 <= k < prev and 0 < v < 2**50
                prev = k
                m,g = divmod(k,129)
                last.setdefault((pair,m),g)
                if (m,g) != (3,0):
                    keys.add((m,int(e)))
    assert len(counts) == 63
    return counts,last,keys


def report(indices,counts,last,keys):
    attempts = [(i,(e,c)) for i in indices for m,e in keys if i <= m for c in range(21)]
    live = [(i,(e,c)) for i in indices for m,e in keys if i <= m for c in range(21)
            if last.get(((e,c),m-i),-1) >= i]
    print(indices,len(attempts),len(live),sum(129-i for i,p in live))
    for groups in (Counter(p for i,p in live),Counter(live)):
        v = groups.values()
        print(len(groups),min(v),median(v),max(v))
    for subset in (attempts,live):
        costs = [sum(counts[p] for p in {p for i,p in subset}),
                 sum(counts[p] for i,p in set(subset)),
                 sum(counts[p] for i,p in subset)]
        print(*costs)


if __name__ == '__main__':
    data = inputs(Path(sys.argv[1]))
    for indices in (range(34),range(30),[4]):
        report(indices,*data)
