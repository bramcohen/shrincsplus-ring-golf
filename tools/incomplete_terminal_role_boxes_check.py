"""Check weighted role sums over arbitrary subfamilies of small product sets."""
from itertools import product
from math import prod

count = 0
for n in range(5):
    options = list(product(range(2), repeat=n))
    prices = [prod(i+v for i, v in enumerate(xs)) for xs in options]
    bound = prod(2*i+1 for i in range(n))
    for mask in range(1 << len(options)):
        total = sum(a for j, a in enumerate(prices) if mask & (1 << j))
        assert total <= bound
        count += 1
print(count, "weighted subfamilies")
