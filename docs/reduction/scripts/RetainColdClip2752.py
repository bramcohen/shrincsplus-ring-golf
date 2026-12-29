"""Check the excluded digits of each type of packed cold product."""
from itertools import product
from functools import cache


@cache
def factor(left, right, n):
    return (1 + (left << 128) + (right << (29*128)))**n


def check():
    terms = tests = 0
    for a, b, c, e in product(range(2), repeat=4):
        for i, j, k in product(range(6), repeat=3):
            n = i+j+k+a+b+c+e
            if n > 5:
                continue
            terms += 1
            word = (factor(1, 1, i) * factor(1, 2, j) * factor(1, 4, c) * factor(1, 8, e)
                    * factor(2, 2, k) * factor(4, 4, a) * factor(8, 8, b))
            for u in range(7):
                for v in range(7-u):
                    if n < u+v:
                        tests += 1
                        assert (word >> (128*(u+29*v))) % (1 << 128) == 0
    return terms, tests


if __name__ == "__main__":
    print(*check())
