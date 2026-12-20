"""Check temporal separation and column completion on the eight-slot window."""
from itertools import product


def step(x,b):
    return (2*x+b)%2049


count = 0
for bits in product(range(2),repeat=8):
    sites = [0]
    for b in bits:
        sites.append(step(sites[-1],b))
    marks = {}
    for i in range(8):
        sibling = step(sites[i],1-bits[i])
        for j in range(9-i):
            width = 2**j
            for x in range(width//2+1):
                offset = 1024+x
                val = (sibling*width+(offset if bits[i] else width-1-offset))%2049
                key = (i+1+j,val)
                assert key not in marks
                marks[key] = i
    for (t,x),i in marks.items():
        for u in range(t+1,10):
            for y in range(2**(u-t)):
                assert (u,(2**(u-t)*x+y)%2049) not in marks
        count += 1
print(count,"outer markers")
