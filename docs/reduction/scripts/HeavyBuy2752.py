"""Additional directed brackets in the existing sweep. Python only."""
from pathlib import Path
from math import ceil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarly as early

s = early.sweep

def price(u,q,w,es):
    old = 0
    cost = s.spill(u,q)
    for e in es:
        term=s.valued(u,q,e,e,1)-(s.valued(u,q,e,old,-1) if old else 0)
        assert term>=0
        cost+=term
        old=e
    s.layers.cache_clear()
    return ceil(cost*w)

def main():
    assert s.EXITS==(1,2,3,5,8,13,20,29)
    for (u,q),w in sorted(early.weights().items()):
        if 46<=q<=49:
            old=price(u,q,w,s.EXITS)
            choices=[]
            for add in ((4,), (6,), (10,), (4,6,10)):
                choices.append(old-price(u,q,w,sorted(s.EXITS+add)))
            print(u,q,old,*choices,flush=True)

if __name__=='__main__':
    main()
