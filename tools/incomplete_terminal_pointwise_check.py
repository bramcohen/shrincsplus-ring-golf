"""Check a finite cover summed in target then ledger order."""
from itertools import product
count = 0
for n in range(6):
    for choices in product(range(1,8),repeat=n):
        total = sum((i+1)*bool(x) for i,x in enumerate(choices))
        bills = [[sum(i+1 for i,x in enumerate(choices) if x & (1 << j) and i%2==b)
                  for j in range(3)] for b in range(2)]
        assert total <= sum(map(sum,bills))
        count += 1
print(count, "pointwise covers")
