"""Counts for a direct scalar certificate instead of validating packed sweeps."""
from collections import Counter
from itertools import accumulate
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from AreaSweepSuffix2752 import counts
from D1Schedule2752 import block

def main():
    assert __debug__
    for which in ['mixed','regular']:
        work=Counter()
        lengths=range(7 if which=='mixed' else 9,37)
        for L in lengths:
            d=block(L) if which=='mixed' else 16
            N=2049-L
            for g in (L-1,L):
                rows=counts(g)
                allp=[0]+list(accumulate(x for x,y,z in rows))
                live=[0]+list(accumulate(y for x,y,z in rows))
                for a in range(0,N,d):
                    end=min(N,a+d)
                    work.update(rows=2*end,reads=2*allp[end],live=2*live[end],anchors=2)
        print(which,sorted(work.items()))
        for cost in (1,2,3,4,5):
            us=2*(10*work['rows']+cost*work['live'])
            print(cost,us)
if __name__=='__main__':
    main()
