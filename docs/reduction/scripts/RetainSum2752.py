"""Check both directed endpoint files and print outward decimal totals."""
from fractions import Fraction as Q
from math import ceil, floor, isclose
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def read(path):
    out = {}
    for line in Path(path).read_text().splitlines():
        load, a, b, c, _ = line.split()
        assert int(load) == len(out)+3
        out[int(load)] = tuple(Q(float.fromhex(x)) for x in (a,b,c))
    assert len(out) == 26
    return out


def dec(x, upper):
    n = (ceil if upper else floor)(x*10**9)
    return ("-" if n<0 else "") + f"{abs(n)//10**9}.{abs(n)%10**9:09}"


def interval(a,b):
    assert 0 <= b-a < Q(1,10**6)
    return dec(a,False),dec(b,True)


if __name__ == "__main__":
    lo,hi = map(read,sys.argv[1:3])
    for q in lo:
        a,b,c = lo[q]
        d,e,f = hi[q]
        assert 0<=a<=d and 0<=b<=e and 0<=c<=f
        assert c<=a+b<=d+e<=f
    if len(sys.argv)>=4:
        rows = Path(sys.argv[3]).read_text().splitlines()
        assert [r.split()[0] for r in rows] == ["3","4","5"]
        for line in rows:
            q,*row = line.split()
            assert len(row)==3
            for value,target in zip(row,lo[int(q)]):
                assert isclose(float(value),float(target),rel_tol=1e-11)
    for first,end in ((3,8),(9,11),(12,19),(20,28),(9,28),(3,28)):
        cols = []
        for i in range(3):
            a,b = (sum(r[q][i] for q in range(first,end+1)) for r in (lo,hi))
            cols.append(interval(a,b))
        print(first,end,*cols)
    a,b = (sum(x[1] for x in rows.values()) for rows in (lo,hi))
    x,y = (sum(x[2] for x in rows.values()) for rows in (lo,hi))
    terminal = Q('103.713903664')
    warm = Q('958.914184783')
    for name,l,r in (('installed',x,y),('warm + difference',warm+a,warm+b)):
        print(name,'with terminal before fee',interval(l+terminal,r+terminal))
        for cap in ('1064.02','1154.15','1432',*sys.argv[4:]):
            print('room at',cap,interval(Q(cap)-r-terminal,Q(cap)-l-terminal))
    ceilings = {
        (3,8): (340005,45769,385774),
        (9,11): (8217463,1280003,9497465),
        (12,19): (362744108,61774904,424519011),
        (20,28): (546881397,91214549,638095945),
        (9,28): (917842967,154269454,1072112421),
        (3,28): (918182972,154315223,1072498194),
    }
    for (first,end),values in ceilings.items():
        for i,cap in enumerate(values):
            assert cap-1 < 10**6 * sum(lo[q][i] for q in range(first,end+1))
            assert 10**6 * sum(hi[q][i] for q in range(first,end+1)) < cap
