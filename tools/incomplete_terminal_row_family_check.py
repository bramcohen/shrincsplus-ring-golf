"""Group by repair roles and charge each compatible continuation once."""
from itertools import product
from math import prod

count = 0
for n in range(5):
    for split in range(n+1):
        rows = list(product(range(2), repeat=n))
        for bound in range(n+1):
            selected = [xs for xs in rows if sum(xs) <= bound]
            keys = {xs[:split] for xs in selected}
            def fee(xs):
                return prod(1+x for x in xs)
            maximum = max(sum(fee(xs[split:]) for xs in selected if xs[:split]==key)
                          for key in keys)
            assert sum(map(fee, selected)) <= sum(map(fee,keys))*maximum
            count += 1
print(count, "repair and continuation families")
