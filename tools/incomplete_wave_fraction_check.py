"""Verify fresh and reused fractional site charges over width classes."""
from fractions import Fraction as F
from itertools import product


def test():
    count = 0
    for inner, slot, depth in product(range(2), range(1, 5), range(2, 9)):
        rows = [(1024//2**j-512//2**depth, 1+2**(j-1-inner), 3*2**j, slot+j <= 4)
                for j in range(2+inner, depth+1)]
        for v, early, used in product((1, 2, 7, 64, 256, 512), range(2), range(2)):
            price = sum(F((r if used else n)*min(v, w), (2048 if used else 1)*v)
                        for w, n, r, e in rows if e == early)
            charge = sum(F(min(v, w), v)*(F(r, 2048) if used else n)
                         for w, n, r, e in rows if e == early)
            assert price == charge
            count += 1
    print(count, "fractional marker sums")


if __name__ == "__main__":
    test()
