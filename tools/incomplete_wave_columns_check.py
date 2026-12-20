"""Four independent rank columns with a target shared within each column."""
from collections import Counter
from itertools import product


def check():
    def masks(col):
        return tuple(int(y < col[0]) for y in col[1:])

    sizes = (3, 2, 2, 2, 2)
    rows = list(product(*map(range, sizes)))
    for n in range(1, 4):
        hist = Counter()
        for row in product(rows, repeat=n):
            a, b, c, d, z = zip(*row)
            hist[masks(a), masks(b), masks(c), masks(d), z] += 1
        small = Counter(masks(col) for col in product(range(2), repeat=n))
        middle = Counter(masks(col) for col in product(range(3), repeat=n))
        assert hist == Counter({
            (a, b, c, d, z): middle[a]*small[b]*small[c]*small[d]
            for a, b, c, d in product(middle, small, small, small)
            for z in product(range(2), repeat=n)})
        print(n-1, "helpers,", sum(hist.values()), "rank draws")


if __name__ == "__main__":
    check()
