"""Exact lane numerators with binary64 export for numerical comparison."""
from collections import Counter
from pathlib import Path
from time import monotonic
import sys
import re
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeSixRank as rank
import Uniform2754WorkerThreeMenuRank as last


def panels(a,phase):
    buckets = [Counter() for _ in range(16)]
    rad, entries = rank.raw(a)
    for m,w,C,offers in entries:
        lo, hi, _ = offers[1-phase]
        buckets[m][C,lo+hi,hi] += w
    return rad,buckets


def products(q,buckets,X):
    # Reuse packed powers over all three input counts.
    stride = 19*q+16
    mask = (1 << stride)-1
    packed = {}
    for bucket in buckets:
        cells = [[[0]*(q-n+1) for n in range(t,q+1)] for t in range(q+1)]
        for (C,U,V),freq in bucket.items():
            (c1,c0),(u1,u0),(v1,v0) = (divmod(z,X) for z in (C,U,V))
            assert max(c1+c0,u1+u0,v1+v0) < 2**19
            z = freq
            for block in cells:
                p = z
                for row in block:
                    r = p
                    row[0] += r
                    for k in range(1,len(row)):
                        r = r*c0+((r*c1)<<stride)
                        row[k] += r
                    p = p*u0+((p*u1)<<stride)
                z = z*v0+((z*v1)<<stride)
        for t,block in enumerate(cells):
            for n,row in enumerate(block,t):
                for k,z in enumerate(row):
                    packed.setdefault((k+n,n,t),[]).append(z)
    for (l,n,t),data in packed.items():
        for j in range(l+1):
            row = [v & mask for v in data]
            data = [v >> stride for v in data]
            for bit in (1,2,4,8):
                for m in range(16):
                    if not bit&m:
                        row[m] -= row[m|bit]
            yield (l,n,t,j),row
        assert not any(data)


def check_root(data):
    from Uniform2754WorkerThreeSixPrefix import read, T
    src = read(T+"Light")
    for l in range(1,29):
        for tag in range(2):
            marker = "true" if tag else "false"
            match = re.search(rf"\| {l}, {marker} => (0x[0-9a-f]+)",src)
            packed = int(match[1],16)
            for k in range(l+1):
                packed,word = divmod(packed,1 << 560)
                assert data[l,0,0,k,0,tag] == word/(1 << 500)
            assert not packed


def lanes(q,path):
    assert q==28
    t0 = monotonic()
    d = q+1
    H = 1 << 500
    for a in (4,0,1,2,3):
        raw = []
        for phase in range(2):
            rad,buckets = panels(a,phase)
            if a:
                raw.append(dict(products(q,buckets,rank.X)))
            else:
                raw.append({(l,0,0,j):[
                    sum((-1)**m.bit_count()*sum(w*((C**l >> (576*j))%(1<<576))
                        for (C,_,_),w in b.items()) for m,b in enumerate(buckets))]
                    for l in range(d) for j in range(l+1)})
        mmax = 16 if a==4 else 1
        data = np.zeros((d,d if a else 1,d if a else 1,d,mmax,2))
        for key,first in raw[0].items():
            l,n,t,j = key
            den = rad*(16*rad)**l*4096**n
            for m in range(mmax):
                v = first[m]
                w = raw[1][key][m]
                data[key+(m,0)] = -(-(max(0,v)*H)//den)/H
                if j < l:
                    data[key+(m,1)] = -(-(max(0,w-v)*H)//(2*den))/H
        if not a:
            check_root(data)
        data.tofile(path/f'a{a}')
        print('lane',a,monotonic()-t0,flush=True)
        del raw,data
    data = np.zeros((d,d,d,d,16))
    for s,p,t,row in last.all_ranks(q):
        for (v,j),value in row.items():
            data[s+p,p,t,j,v] = value/H
    data.tofile(path/'last')
    print("last",monotonic()-t0,flush=True)


if __name__ == '__main__':
    lanes(int(sys.argv[1]),Path(sys.argv[2]))
