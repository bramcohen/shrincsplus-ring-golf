"""Reconstruct mark positions and first-occurrence ranks from route and order."""
from itertools import product

count = 0
for length in range(7):
    for keys in product(range(4), repeat=length):
        names = list(dict.fromkeys(keys))
        order = [names.index(i) for i in keys]
        route = [(i%3, i%2) for i in range(length)]
        tagged = list(zip(route, order))
        assert tagged == [(z,names.index(k)) for z,k in zip(route, keys)]
        assert [names[r] for _,r in tagged] == list(keys)
        count += 1
print(count, "tagged route comparisons checked")
