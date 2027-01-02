"""Trade load groups for computation in the projected part of the late bill."""
from functools import cache
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import sys
import re
import subprocess

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeLateProjection import E, P, group_data, factors, envelope, profiles

from LateLeastFrame2752 import decode, PIN


def bank(name):
    assert name == "Alias29Pooled.lean"
    text = subprocess.check_output(["git", "show", PIN+":src/"+name]).decode()
    return re.sub(r'\(eval% B "([^"]*)"\)',lambda m:str(decode(m[1])),text)


E.data = bank
_, original, keys = group_data()
weights = E.weights({(k,n) for j,k,n in keys})


@cache
def plan(j,k,m):
    width = 16 << k
    length = 1 << (j+1)
    assert 2048*((width*length+2048)//2049 - length//2049) <= (width-1)*length
    nums = factors(j,m)
    grid, witness = P.plan(width,m,j,nums)
    cases = [q for t in range(len(witness)) for q in P.cases(j,t)]
    candidates = sum(m-x-2*p+1 for x,p,_,_ in cases)
    costs = {}
    for n in range(9,m+1):
        if (j,k,n) in keys:
            cap = P.opening(width,n,grid)
            leaf = min(1,Q(2*n,1 << min(11,45-j)))
            costs[n] = ceil(weights[width,n]*2*leaf*envelope(j,n,nums)*Q(cap,(1<<256)*2048**n))
    return len(witness), len(cases), candidates, costs


def schedule(ends):
    for j in range(32,40):
        for k in range(3):
            start = min(n for a,b,n in keys if (a,b)==(j,k))
            for m in ends if j <= 35 and k < 2 else (28,):
                yield j,k,start,m
                start = m+1


def price(groups, expected):
    rows = {}
    stages = cells = candidates = 0
    for j,k,start,m in groups:
        t,c,r,costs = plan(j,k,m)
        stages += t
        cells += c
        candidates += r
        for n in range(start,m+1):
            assert (j,k,n) not in rows
            rows[j,k,n] = costs[n]
    assert rows.keys() == keys and sum(rows.values()) == expected
    print(len(groups),stages,cells,candidates,expected,flush=True)


if __name__ == '__main__':
    print('profiles',sum(len(profiles(n)) for j,k,n in keys))
    price(list(schedule((28,))),725953992)
    price(list(schedule((22,28))),175253352)
    price(list(schedule((20,24,28))),118059891)
    price(original,89133172)
