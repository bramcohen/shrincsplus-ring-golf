"""Count centers and fresh names before assigning prices to fresh names."""
from itertools import product
from fractions import Fraction as Q
from math import prod

count=0
for n in range(7):
    for tags in product(range(4),repeat=n):
        active = [i for i,x in enumerate(tags) if x]
        centers = {i for i,x in enumerate(tags) if x==1}
        fresh = {i for i,x in enumerate(tags) if x>=2}
        marked = {i for i,x in enumerate(tags) if x==3}
        assert sum(i in centers for i in active)==len(centers)
        assert sum(i not in centers for i in active)==len(fresh)
        total = prod(1 if i in centers else Q(3,7) if i in marked else Q(5,9)
                     for i in active)
        assert total == Q(3,7)**len(marked)*Q(5,9)**(len(fresh)-len(marked))
        count+=1
print(count,"labeled guard partitions")
