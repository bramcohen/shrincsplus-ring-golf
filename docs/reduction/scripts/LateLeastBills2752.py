"""Rebuild pooled terminal words and both charge tables from levels and rates."""
from pathlib import Path
import re
import sys
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
from LateLeastReplay2752 import (read, fields, tri, decode, detail, pooled, inputs,
                                 reverse, row, encode, ceildiv)
from late_direct_rounded_pool import pack, quantized
from late_direct_uniform_mass import bound, common

V = common.I.V
h,d = read('LevelData').split('offsets j :=')[1].split('values j :=')
offsets = fields(h,216,15)
levels = fields(d,256*89,23)


def level(p,d,a,r):
    c = levels[offsets[18*(p-32)+d]+tri(a+r)+a]
    q = c>>15
    return min(2**224-1,c if q<2 else (32768+c%32768)<<(q-1))


def rates(f):
    fine,pool = {},{}
    for j in range(9):
        for i in range(2):
            for k in range(j+1):
                d = j-k
                pos = 1740*(5+f)+4*(tri(j)+k)+2*i
                pool[i,k,d] = [(0,s,v) for s,v in pooled[pos]]
                if k<=3:
                    for e in range(d+1):
                        pos = 8*(29+5*286)+4*(1740*f+4*(tri(d)+e)+k)+2*i
                        fine[i,k,e,d-e] = [(o,s,v) for o in range(2) for s,v in detail[pos+o]]
    return SimpleNamespace(fine=fine,pool=pool)


deck = {6+f:rates(f) for f in range(4)}
original = V.pool_table


@patch.object(common,'mass',bound)
def audit(n):
    text = read('Frames'+str(n))
    words = [decode(s) for line in text.splitlines() if line.startswith('def u')
             for s in re.findall(r'"([^"]*)"',line)]
    assert len(words)==12,len(words)
    def rounded(p,n):
        table = original(p,n)
        word = pack([table[s,j-s] for j in range(n+1) for s in range(j+1)])
        assert words[p-32]==word,(n,p)
        return {key:quantized(x,14) if x else 0 for key,x in table.items()}

    def code(v):
        return encode(ceildiv(v,1<<(38*n-151))) if v else 0

    count = total = 0
    bills = inputs(n)[1]
    assert set(bills)=={8,9,10}
    for b,(fine,pool) in bills.items():
        with patch.object(V.T,'level',level),patch.object(V,'pool_table',rounded):
            kept,other = common.prices(n,range(4*b,4*b+4),deck)
        for d in range(n+1):
            for k in range(d+1):
                for i in range(2):
                    c = code(other(i,k,d-k))
                    old = pool[2*(tri(d)+k)+i]
                    assert old==c,(n,b,i,k,d,old,c)
                    total += 1
        for j,old in enumerate(fine):
            if old:
                a,k,x,y,z,t = row(n,reverse[j//2])
                assert a==3
                tag = 2*(t&1)+6*((t>>1)&1)+18*(t>>2)
                c = 1+code(kept(j%2,k,x,y,z,tag))
                assert old==c,(n,b,j,k,x,y,z,t,old,c)
                count += 1
    return count,total


if __name__=='__main__':
    # The historical evaluator prunes this part of the last four dates.
    for p in range(40,44):
        for d in V.T.degrees(p):
            assert all(level(p,d,a,r)==0 for a in range(29-d)
                       for r in range(29-d-a) if a+r>4)
    counts = []
    for n in map(int,sys.argv[1:] or range(7,29)):
        counts.append(audit(n))
        print(n,*counts[-1],flush=True)
    if not sys.argv[1:]:
        assert list(map(sum,zip(*counts)))==[92022,26466]
