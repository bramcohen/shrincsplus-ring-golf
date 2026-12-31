"""Bound pooled width overhead for the Walk from an individual price table."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeWalkBill2752 as W
from Uniform2754WorkerThreeSixInputs import scale


def rate(u,b):
    d,n=scale(u,b)
    return F(n,d)


def estimate(b):
    paid=total=0
    by=[0]*3
    for q in range(6,29):
        for i,u in enumerate(W.WIDTHS):
            x=ceil(W.width_price(q,u,W.UPPER[q][i]))
            ratios=[rate(16,j)/rate(u,j) for j in range(b,8)]
            assert ratios[0]==max(ratios) and min(ratios)>=1
            y=ceil(x*ratios[0]**q)
            paid+=x
            total+=y
            by[i]+=y-x
    assert paid==113464697411 and sum(by)==total-paid
    print(b,total,total-paid,*by)


for b in (5,4,3,2):
    estimate(b)
