"""Check that the center flag selects precisely the equal-site role."""
from itertools import product

def step(x,b):
    return (2*x+b)%2049
def alias(x,y):
    return (x-y)%2049 in (1024,1025)

count = 0
for y in (0,1024,2048):
    for x,c in product(range(2049), range(2)):
        v = [(0,(x-y)%2049)] if x==y or alias(x,y) else []
        for d in range(2):
            if alias(step(x,c),step(y,d)):
                v.append((1,(step(x,c)-2*y)%2049))
        if v:
            assert len(set(v))==1
            assert (v[0][1]==0)==(x==y)
            count+=1
print(count, "guard role witnesses")
