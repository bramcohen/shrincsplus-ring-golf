"""Compare the nested trace with direct masks, counts and products."""
from itertools import product
from math import prod

count = 0
for size in range(5):
    for xs in product(list(product((0, 5, 10, 15), range(2), range(2))), repeat=size):
        mask, live, marks, mass = 15, 0, 0, 7
        for m, l, t in reversed(xs):
            mask &= m
            live += l
            marks += t
            mass *= m + l + t
        assert all(bool(mask & (1 << i)) == all(m & (1 << i) for m, _, _ in xs)
                   for i in range(4))
        assert live == sum(l for _, l, _ in xs)
        assert marks == sum(t for _, _, t in xs)
        assert mass == 7 * prod(m+l+t for m, l, t in xs)
        count += 1
print(count, "trace summaries")
