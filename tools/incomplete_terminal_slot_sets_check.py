"""Separate each repair slot from all later slots and count the marked labels."""
from itertools import product
count=0
for n in range(6):
    for assignments in product(range(5),repeat=n):
        sets=[{i for i,x in enumerate(assignments) if x==j} for j in range(4)]
        rest=set.union(*sets)
        for v in sets:
            assert v<=rest
            rest-=v
        assert not rest
        count+=1
print(count,"disjoint slot assignments")
