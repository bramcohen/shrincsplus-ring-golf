"""Disjoint write schedule and live sizes of the RT-14b direct bank."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from LateLeastReplay2752 import detail, pooled, tri

used = [set(),set()]
counts = Counter()


def write(pool,pos,j):
    table = pooled if pool else detail
    seen = used[pool]
    assert 0<=pos<len(table) and pos not in seen
    seen.add(pos)
    assert all(s<=j for s,_ in table[pos])
    counts['slots'] += j+1


for k in range(29):
    for flag in range(4):
        write(0,8*k+flag,k)
for f in range(5):
    for j in range(11):
        for d in range(j+1):
            for e in range(d+1):
                rank = j*(j+1)*(j+2)//6+tri(d)+e
                for flag in range(8):
                    write(0,8*(29+286*f+rank)+flag,j)
    for j in range(29):
        for k in range(j+1):
            for flag in range(4):
                write(1,1740*f+4*(tri(j)+k)+flag,j)
for f in range(4):
    for j in range(9):
        for k in range(j+1):
            d = j-k
            for i in range(2):
                write(1,1740*(5+f)+4*(tri(j)+k)+2*i,j)
            if k<4:
                for e in range(d+1):
                    for flag in range(4):
                        write(0,8*(29+5*286)+4*(1740*f+4*(tri(d)+e)+k)+flag,j)

for seen,table in zip(used,(detail,pooled)):
    assert all(not row or p in seen for p,row in enumerate(table))
    cells = sum(map(len,table))
    print('headers visited, headers allocated, body',len(seen),len(table),cells)
    print('blocks', (len(table)+255)//256, (cells+255)//256)
print('scalar demands', counts['slots'])
print('packed evaluations', 2*3, 5*tri(11)*4*3, 5*29*4, 3*tri(9)*4*2)
