"""Silent helpers contribute the all-ones mask, including empty words."""
from itertools import product

count = 0
for n in range(5):
    for xs in product(range(17), repeat=n):
        active = [x for x in xs if x != 16]
        m = 15
        for x in active:
            m &= x
        for i in range(4):
            assert bool(m & (1 << i)) == all(x == 16 or x & (1 << i) for x in xs)
        count += 1
print(count, "active masks")
