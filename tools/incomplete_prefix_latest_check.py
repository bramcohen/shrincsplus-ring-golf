"""Check chronological release when primary lists contain repeated labels."""
from itertools import product

count = 0
for n in range(5):
    for xs in product(tuple(product(range(3), (0, 1, 9, 10))), repeat=n):
        for i in range(3):
            dates = [d for j, d in xs if j == i]
            latest = max(dates, default=0)
            assert latest < 11
            assert all(d <= latest for d in dates)
            if dates:
                assert (i, latest) in xs
            count += 1
print(count, "primary release dates checked")
