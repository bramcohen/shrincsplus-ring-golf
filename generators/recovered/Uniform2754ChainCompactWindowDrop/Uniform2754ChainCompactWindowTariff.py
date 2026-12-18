"""Depth-dependent prices shared by the two possible earlier debits.
For a marker at relative slot d and depth c the previous 10- or 11-step
obligation, if any, is at slot d+c-9 or d+c-10 respectively."""
import os
from functools import cache

@cache
def tariff(code):
    v=tuple(int(x)for x in os.environ.get('WINDOW_TARIFF','').split(',')if x)
    if not v:return (code,)*9
    assert len(v)==8 and min(v)>=100 and max(v)<=175
    return v+(v[-1],)

def due(code,d,c):
    r=d+c-9
    if r<1:return 100
    v=tariff(code)
    return max(v[r-1],v[r-2]if r>1 else 100)

def charge(code,d):
    return tariff(code)[d-1]

@cache
def curve():
    return (100,)+tuple(int(x)for x in os.environ.get('WINDOW_CURVE','110,110,112,115,125,135,150,175').split(','))

def active(code,d,c):
    if isinstance(code,tuple):
        return curve()[c] if d+c>=9+code[0] else 100
    return due(code,d,c)
