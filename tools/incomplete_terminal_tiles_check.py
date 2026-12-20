"""Both predecessor tiles preserve a late guard contact at date 45."""
from itertools import product

def step(x,b):
    return (2*x+b)%2049

images = set()
for y,branch,last in product(range(1024,1027),range(2),range(2)):
    x,bit = divmod(y+2049*branch,2)
    assert x not in (0,1024,1025)
    assert step(x,bit) == y
    assert step(step(x,bit),last) == step(y,last)
    assert step(step(x,bit),1-last) == step(y,1-last)
    images.add((x,bit,last))
assert len(images)==12
print("12 late guard tiles")
