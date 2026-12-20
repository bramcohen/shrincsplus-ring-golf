"""Compare two-stage latest spot selection with each helper's last level."""
from itertools import product

count = 0
for length in range(7):
    for keys in product(range(4), repeat=length):
        names = list(dict.fromkeys(keys))
        route = [(i%3, (i%3+k)%2) for i,k in enumerate(keys)]
        ranked = list(zip(route, (names.index(k) for k in keys)))
        for r,k in enumerate(names):
            spots = {z for z,a in ranked if a == r}
            level = max(h for h,x in spots)
            x = max(x for h,x in spots if h == level)
            assert (level,x) == max(z for z,key in zip(route,keys) if key == k)
            count += 1
print(count, "latest spot comparisons checked")
