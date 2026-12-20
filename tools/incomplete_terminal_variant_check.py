"""A repair assignment determines a marked-position set and the menu entry for each name."""
from itertools import permutations,product
count=0
for n in range(1,6):
    for labels in permutations(range(n)):
        for mask in range(2**n):
            marked = {i for i in range(n) if mask>>i&1}
            positions = {i for i,key in enumerate(labels) if key in marked}
            assert len(positions)==len(marked)
            assert {labels[i] for i in positions}==marked
            count+=1
print(count,"marked position assignments")
