"""Optimize area block groups for the mixed 60-lane schedule."""
import sys
from pathlib import Path
from itertools import accumulate

sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaSweepSuffix2752 import counts


def groups(L, skipped, slope, limit):
    D = 2 if L<=8 else 8 if L<=16 else 16
    S = 17 if L<=8 else 20
    N = 2049-L
    B = (N+D-1)//D
    # Units are microseconds times 29056.
    best = [(0,0,0,0,0,())]
    for t in range(1,B+1):
        n = min(N,t*D)
        options = []
        for width in range(1,min(t,2*S)+1):
            size = max(S,width)
            if n*size>2048*S or D*(2048//D+size+1)>4098:
                continue
            if limit==1 and size>S:
                continue
            c,rows,extra,omit,k,path = best[t-width]
            add = 2*n*(size-S)
            save = skipped[n]
            cost = 2*n*180000000 + 29056*(slope*add-55*save)
            options.append((c+cost,rows+2*n,extra+add,omit+save,k+2,path+(width,)))
        best.append(min(options))
    c,rows,extra,omit,k,path = best[-1]
    assert sum(path)==B
    assert k<=2*((B+S-1)//S)
    return c,rows,extra,omit,k,path


def main():
    assert __debug__
    prev = counts(6)
    stats = {}
    for L in range(7,37):
        cur = counts(L)
        skipped = [0]+list(accumulate(a-b+x-y for (a,b,_),(x,y,_) in zip(prev,cur)))
        prev = cur
        for slope,limit in [(0,1),(150,2),(300,2)]:
            result = groups(L,skipped,slope,limit)
            if L in (7,9,32) and slope==150:
                print(L,result[-1])
            totals = stats.setdefault(slope,[0]*5)
            for i,v in enumerate(result[:-1]):
                totals[i] += 2*v
    for slope,(cost,rows,extra,omit,k) in stats.items():
        print(slope,rows,extra,omit,k,(cost+14528)//29056)


if __name__=="__main__":
    main()
