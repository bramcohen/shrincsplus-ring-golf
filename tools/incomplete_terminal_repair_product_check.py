"""Sum all tails for each repair slot and compare with the product of earliest prices."""
from itertools import product
from fractions import Fraction as Q
from math import prod

count=0
for j in range(36,44):
    for n in range(1,5):
        for ds in product(range(int(n>1),45-j),repeat=n):
            actual=prod(2**(45-j-d)*Q(1,2**((45-j-d)+d)) for d in ds)
            assert actual<=Q(1,2**int(n>1))**n
            count+=1
print(count,"repair products")
