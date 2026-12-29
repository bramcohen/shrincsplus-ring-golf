"""Compare three-index packets, projected digits, and signed last-book prices."""
from pathlib import Path
from math import comb
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuRank import hist, rank, X, Q, R


def packet(q, bucket):
    return sum(f*(c + (a << (560*(q+1))) + (b << (560*(q+1)**2)))**q
               for (c, a, b), f in bucket.items())


def check():
    groups = hist()
    rows = sum(map(len, groups))
    checked = 0
    for q in range(5):
        full = [packet(q, g) for g in groups]
        for p in range(q+1):
            s = q-p
            for y in range(p+1):
                l = p-y
                c = comb(q, y)*comb(q-y, l)
                start = (q+1)*(l+(q+1)*y)
                small = [sum(freq*a**s*b**l*d**y for (a,b,d), freq in g.items())
                         for g in groups]
                den = R*(16*R)**q * 4096**p
                target = rank(s,p,y)
                for j in range(q+1):
                    raw = [(w >> (560*(start+j))) % X for w in full]
                    assert raw == [c*((w >> (560*j)) % X) for w in small]
                    for v in range(16):
                        value = sum((-1)**((x ^ v).bit_count())*raw[x]
                                    for x in range(16) if x & v == v)
                        assert (Q*max(0,value)+den*c-1)//(den*c) == target[v,j]
                        checked += 1
    assert R*620000**28 < X
    print(rows, "histogram rows,", checked, "prices; maximum word slots", 29**3, "to", 29)


if __name__ == "__main__":
    check()
