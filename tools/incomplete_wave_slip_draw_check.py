"""Compare the stored weighted family with sequential draws for every fit mask."""
from fractions import Fraction
from itertools import combinations


def check():
    count = 0
    for n in range(6):
        pool = set(range(n))
        for mask in range(2**n):
            good = {a for a in pool if mask >> a & 1}
            for top in range(4):
                def value(x, y):
                    return Fraction(1+sum(x)+sum(y), 1+len(x)+len(y))
                terms = [(set(x), set(y), Fraction(1, m+1)) for m in range(top+1)
                         for x in combinations(pool, m)
                         for y in combinations(pool.difference(x), m % 2)]
                raw = sum(w*value(x, y) for x, y, w in terms if x <= good and y <= good)
                direct = sum(Fraction(1, m+1)*value(x, y) for m in range(top+1)
                             for x in combinations(good, m)
                             for y in combinations(good.difference(x), m % 2))
                assert raw == direct
                count += 1
    print(count, "slip and draw comparisons")


if __name__ == "__main__":
    check()
