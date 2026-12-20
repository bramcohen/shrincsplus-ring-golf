"""Count assignments to fresh helpers without replacement."""
from itertools import permutations
from math import prod

count = 0
for q in range(8):
    for d in range(q+1):
        for k in range(9):
            total = sum(1 for _ in permutations(range(d, q), k))
            assert total == prod(max(0, q-d-j) for j in range(k))
            count += 1
print(count, "falling assignment counts checked")
