"""Check lookup by first-occurrence rank, including repeated helpers."""
from itertools import product

count = 0
for n in range(7):
    for keys in product(range(4), repeat=n):
        names = list(dict.fromkeys(keys))
        route = [(j%3,j%2) for j in range(n)]
        tagged = list(zip(route, (names.index(k) for k in keys)))
        for i in names:
            found = [z for z,r in tagged if r == names.index(i)]
            assert found == [z for z,k in zip(route, keys) if k == i]
            count += 1
print(count, "rank lookup comparisons checked")
