"""The selected history has the same mask and a weakly smaller weight."""
from fractions import Fraction as F
from itertools import product


def test():
    options = [(j, 15 ^ (1 << j), j % 2, F(j+1, 19)) for j in range(4)]
    count = 0
    for f in range(8):
        for n in range(5):
            for rows in product(options, repeat=n):
                m, i, weight, selected = 15, 0, F(1), F(1)
                for j, a, b, w in rows:
                    m &= a
                    i += b
                    weight *= w
                    selected *= w*int(not ((2*f) & (1 << j)))
                for a in range(16):
                    assert 0 <= selected*(m == a) <= weight*(m == a)
                count += 1
    print(count, "filtered traces")


if __name__ == "__main__":
    test()
