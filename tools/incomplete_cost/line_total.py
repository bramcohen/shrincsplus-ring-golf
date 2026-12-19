#!/usr/bin/env python3
"""The Incomplete line of the sheet, in micro-G, for a price file.

    line_total.py GAPPHASE.csv PRICES.csv [BASELINE.csv]

GAPPHASE.csv is Uniform2754ChainRimPostLagGapPhase.csv; PRICES.csv has the columns of
pack_join_incomp.csv. Each cell is weighted * max(fixed, phase) * tilt, summed over t = 2..28,
and the uniform option multiplies by 11/8. With the archived prices this gives 481.765823.
"""
import csv,sys
from fractions import Fraction as F
fac={}
for r in csv.DictReader(open(sys.argv[1])):
    fac[int(r['width']),int(r['q']),int(r['t'])]=max(F(r['fixed']),F(r['phase']))*F(r['tilt'])
def line(path):
    tot=F(0);by={}
    for r in csv.DictReader(open(path)):
        key=int(r['width']),int(r['q']),int(r['t'])
        if key in fac:
            v=F(r['weighted'])*fac[key];tot+=v;by[key]=v
    return tot,by
tot,by=line(sys.argv[2])
print('directed-free base (x1)',float(tot),'uniform 11/8',float(tot*F(11,8)))
if len(sys.argv)>3:
    t0,b0=line(sys.argv[3])
    print('baseline 11/8',float(t0*F(11,8)),'increase 11/8',float((tot-t0)*F(11,8)),'ratio',float(tot/t0))
    worst=max(b0,key=lambda k:by.get(k,0)-b0[k]);print('largest cell increase',worst,float((by.get(worst,0)-b0[worst])*F(11,8)))
