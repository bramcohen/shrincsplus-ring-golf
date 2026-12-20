"""Appending a labeled run updates the intersection, survivors, marks and mass."""
from itertools import product
from collections import Counter

base = [(i%16,i%4,i%3,i+1) for i in range(31)]
items = [(m,live,m+1) for m,live in product(range(16),range(2))]
for mark in (0,1):
    direct,via = Counter(),Counter()
    for (m,i,r,w),(h,b,c) in product(base,items):
        direct[m&h,i+b,r+mark]+=w*c
    for h,b,c in items:
        for i,r in product(range(5),range(4)):
            if b<=i and mark<=r:
                for m,j,k,w in base:
                    if (j,k)==(i-b,r-mark):
                        via[m&h,i,r]+=w*c
    assert direct==via
print("1984 labeled trace extensions")
