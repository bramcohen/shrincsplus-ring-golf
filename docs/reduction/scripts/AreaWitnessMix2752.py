"""Mixed scalar and packed witnesses on whole variable-width sweeps."""
import sys
from itertools import accumulate
from fractions import Fraction
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaOutput2752 import main as replay
from AreaVariableWidth2752 import groups
from AreaSweepSuffix2752 import counts


def main(exe):
    assert __debug__
    jobs = []
    data = []
    replay(exe,lambda *args:data.append(args))
    for lane,left,right in data:
        L = lane["L"]
        N = 2049-L
        d = 2 if L<=8 else 8 if L<=16 else 16
        skipped = [0]+list(accumulate(a-b+x-y for (a,b,_),(x,y,_)
                                       in zip(counts(L-1),counts(L))))
        path = groups(L,skipped,150,2)[-1]
        for g,side in ((L-1,left),(L,right)):
            units = [0]+list(accumulate(10+min(e,g+2*(e & -e)) for e in range(N)))
            lo = 0
            for width in path:
                hi = min(N,lo+width*d)
                gen = sum(units[min(N,y+d)] for y in range(lo,hi,d))
                bits = sum(x.bit_length()+7 for x in side[lo:hi])
                assert min(side[lo:hi])>0
                size = (((bits+7)//8)*5+3)//4
                # Costs in half microseconds.
                gain = gen-166*(hi-lo)
                jobs.append((Fraction(gain,size),size,gain,gen,L,hi))
                lo = hi
            assert lo==N
    jobs.sort(reverse=True)
    total = sum(j[3] for j in jobs)
    print(len(jobs),sum(j[1] for j in jobs),total)
    for limit in (128000,256000,512000,1024000):
        left = limit
        gain = count = short = 0
        for rate,size,diff,gen,L,hi in jobs:
            if size>left or diff<=0:
                continue
            left -= size
            count += 1
            gain += diff
            short += L<=8
        print(limit,limit-left,count,short,gain,total-gain)


if __name__=="__main__":
    main(sys.argv[1])
