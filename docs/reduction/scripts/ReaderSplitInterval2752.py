"""Refine the ReaderEmpty replay with the closed interval of needed splits."""
from hashlib import sha256
import sys
s=sys.stdin.read()
assert sha256(s.encode()).hexdigest()=='92f4645438836b729d6b8bd44336293807a4832ebbfc00d4021c9932afdb9a37'
s=s.replace('def states(j):','def supported(j):')
s=s.replace('def kernel():','''def states(j):
    for k,x,y,h,w in supported(j):
        if 1<=k+y<=8 and (j!=1 or k+x+y<=8):
            yield k,x,y,h,w

def splits(k,d):
    z=range(max(0,k+d-8),d+int(k>0))
    assert len(z)<=8
    return z

def kernel():''')
assert s.count('range(start,min(start+8,d+1))')==2
s=s.replace('range(start,min(start+8,d+1))','splits(k,d)')
s=s.replace('for k,d,y,h,w in states(j):','for k,d,y,h,w in supported(j):')
s=s.replace('for start in range(0,d+1,8):\n                width = min(8,d+1-start)','''if not splits(k,d) or (j==1 and k+d>8):
                continue
            for start in [splits(k,d).start]:
                width = len(splits(k,d))''')
assert s.count(' * ((d+8)//8)') == 2
s=s.replace(' * ((d+8)//8)','')
print(s,end='')
