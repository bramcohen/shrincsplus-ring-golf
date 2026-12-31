"""Exact range of cardinalities for the late forest by endpoint ages."""
from itertools import product

tree = {}
for height in range(1,9):
    left = [(0,None,1,1)]
    right = [(None,0,1,1)]
    for (l,r), (lo,hi) in tree.items():
        row = (l+1,r+1,lo,hi)
        left.append(row)
        right.append(row)
    tree = {}
    for (l,a,u,v),(b,r,w,x) in product(left,right):
        drop = int(a is not None and a==b)
        low, high = tree.get((l,r),(2**height,0))
        tree[l,r] = min(low,u+w-drop), max(high,v+x-drop)
    bounds = (1,1) if height==1 else (min(t[0] for t in tree.values()),
                                         max(t[1] for t in tree.values()))
    print("slot",44-height,"boundary pairs",len(tree),"forest size",bounds)
