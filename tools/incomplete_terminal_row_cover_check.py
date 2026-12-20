"""Check that charging every compatible layout covers overlapping assignments."""
from itertools import product

count = 0
for n in range(5):
    rows = list(product(range(2), repeat=n))
    for layouts in product(range(1, 4), repeat=n):
        fits = [x for x in rows if all(m & (1 << i) for i, m in zip(x, layouts))]
        for cut in range(n+1):
            for q in (0, 1, 3):
                def fee(x):
                    return q ** sum(x)
                total = sum(map(fee, fits))
                bound = sum(fee(y) * sum(fee(x[cut:]) for x in fits if y == x[:cut])
                            for y in product(range(2), repeat=cut))
                assert total == bound
                assert total <= sum(map(fee, rows))
                count += 1
print(count, "weighted covers")
