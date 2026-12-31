"""Measure nonzero runs of area units in the mixed schedule."""
from fractions import Fraction
from itertools import accumulate, groupby
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[3]
sys.path.insert(0,str(root/"generators"/"AreaForward"))
sys.path.insert(0,str(root/"docs"/"reduction"/"scripts"))
import sweep_gen as sg
from AreaVariableWidth2752 import groups
from AreaSweepSuffix2752 import counts


def measure(L,slopes):
    prev,cur = counts(L-1),counts(L)
    skipped = [0]+list(accumulate(a-b+x-y for (a,b,_),(x,y,_) in zip(prev,cur)))
    D = 2 if L<=8 else 8 if L<=16 else 16
    n = 2049-L
    h = 10-(L-1).bit_length()
    base = {7:1043905 if L==7 else 1047991,6:1081258,5:1169118,4:1366838}[h]
    pos = [sg.decode(e)[0] for e in range(n)]
    for denom in (5,1000000):
        I,E = sg.nodeTables(Fraction(base,10**6),6 if L==7 else 5,Fraction(1,denom),h,16384)
        P = dict(I=I,E=E,L=L+D-1,h=h)
        units = [[sg.units(P,0,j,d) for d in range(2049)] for j in range(11)]
        for slope in slopes:
            path = groups(L,skipped,slope,1 if slope==0 else 2)[-1]
            a = 0
            rows = digits = active = runs = unique = 0
            for size in path:
                stop = min(n,a+size*D)
                for e,j in enumerate(pos[:stop]):
                    idx = (a-e)%2049
                    table = units[j]
                    z = table[idx:idx+size*D:D]
                    if len(z)<size:
                        z += table[idx+len(z)*D-2049:idx+size*D-2049:D]
                    assert len(z)==size and max(z)<2**24
                    rows += 1
                    digits += size
                    active += size-z.count(0)
                    runs += sum(1 for u,_ in groupby(z) if u)
                    unique += len(set(z)-{0})
                a = stop
            assert a==n
            yield slope, [2*t for t in (rows,digits,active,runs,unique)]


def main():
    assert __debug__
    totals = {s:[0]*5 for s in (0,150,300)}
    for L in range(7,37):
        for slope,values in measure(L,totals):
            totals[slope] = [a+b for a,b in zip(totals[slope],values)]
    for s,v in totals.items():
        print(s,*v)


if __name__=="__main__":
    main()
