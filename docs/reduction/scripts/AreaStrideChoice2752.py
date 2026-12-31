"""Minimize the live-read proxy under three independent ratio ceilings."""
from pathlib import Path
import sys
from fractions import Fraction as F
from math import ceil
from itertools import product
def choose(lines,extended=False):
    rows={}
    for row in lines:
        t=row.split()
        if len(t)==1:
            assert t[0]=='a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1'
            break
        L,x,d,old,new=map(int,t[:5])
        lane=(L,x)
        group=rows.setdefault(min(L,9),{})
        menu=group.setdefault(lane,[(F(1),0,2 if L<9 else 8 if L<=16 else 16)])
        menu.append((F(new,old),int(t[6]),d))
    else:
        raise ValueError("incomplete replay")
    def picks(g):
        menus=rows[g]
        assert len(menus)==((56 if extended else 16) if g==9 else 2)
        for cap in sorted({r for m in menus.values() for r,_,_ in m if r>=1}):
            chosen=[max((s,d) for r,s,d in m if r<=cap) for m in menus.values()]
            yield ceil(10**6*cap),sum(s for s,d in chosen),tuple(d for s,d in chosen)
    weights=(21283,8372,3044)
    options=[]
    for p in product(*(picks(g) for g in (7,8,9))):
        r,s,d=zip(*p)
        extra=ceil(F(sum(w*(v-10**6) for w,v in zip(weights,r)),10**6))
        options.append((sum(s),-extra,r,d))
    budgets=(5,10,20,30,50,75,100,150,200)
    for budget in ((0,)+budgets if extended else budgets):
        s,neg,r,d=max(z for z in options if -z[1]<=1000*budget)
        print(budget,s,-neg,*r,*d)
if __name__=="__main__":
    if len(sys.argv)==1:
        choose(sys.stdin)
    else:
        lines=Path(sys.argv[1]).read_text().splitlines()
        more=Path(sys.argv[2]).read_text().splitlines()
        assert lines[-1]==more[-1] and (len(lines),len(more))==(85,505)
        choose(lines[:-1]+more,True)
