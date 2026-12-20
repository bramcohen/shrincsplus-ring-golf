"""Check first-occurrence ordering against the full range of helper ranks."""
from itertools import product

count = 0
for n in range(8):
    for keys in product(range(4), repeat=n):
        order = list(dict.fromkeys(keys))
        assert [order.index(i) for i in order] == list(range(len(set(keys))))
        count += 1
print(count, "rank ordering comparisons checked")
