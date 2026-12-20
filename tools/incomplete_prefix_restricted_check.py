"""Check that removing earlier occurrences keeps each last occurrence once."""
from itertools import product
count = 0
for n in range(8):
    for route in product(range(4), repeat=n):
        earlier = {i for i,x in enumerate(route) if x in route[i+1:]}
        if len(earlier) > 2:
            continue
        last = [max(j for j,y in enumerate(route) if x == y) for x in dict.fromkeys(route)]
        assert sorted(last) == [i for i in range(n) if i not in earlier]
        count += 1
print(count, "restricted routes checked")
