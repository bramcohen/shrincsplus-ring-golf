"""A single digit is uniform after summing out all other coordinates."""
from itertools import product
from collections import Counter

count = 0
for dims in product(range(1, 5), repeat=3):
    data = list(product(*(range(d) for d in dims)))
    for j, radix in enumerate(dims):
        freq = Counter(v[j] for v in data)
        assert all(freq[i]*radix == len(data) for i in range(radix))
        count += 1
print(count, "coordinate marginals checked")
