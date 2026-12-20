"""Check simultaneous future rank replacement for target and two helpers."""
from itertools import product

ranks = list(product(range(2), repeat=3))
pop = list(product(ranks, repeat=3))
for d in range(4):
    def prefix(x):
        return all(x[0][i] <= max(x[1][i], x[2][i]) for i in range(d))

    def suffix(x):
        return all(x[0][i] < x[1][i] or x[2][i] for i in range(d, 3))

    assert sum(prefix(x) and suffix(x) for x in pop)*len(pop) == (
        sum(prefix(x) for x in pop)*sum(suffix(x) for x in pop))
    for x in pop:
        for y in pop:
            z = tuple(a[:d]+b[d:] for a, b in zip(x, y))
            assert prefix(z) == prefix(x) and suffix(z) == suffix(y)
print(4*len(pop)**2, "rank trades")
