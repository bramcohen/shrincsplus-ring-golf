"""Clear the denominators of all terminal degree levels."""

from collections import Counter
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeLateTail as T
from late_direct_round_rates import quantized

Z8 = T.WORD**58 * T.RADIX**2 * T.G.INVOICE_DEN
Z4 = T.WORD**29 * T.RADIX * T.G.INVOICE_DEN


def whole(x):
    assert x.denominator == 1 and x >= 0
    return x.numerator


@cache
def end8(a, r):
    assert a+r <= 29
    return whole(Z8*T.final8(a, r))


@cache
def end4(a, r):
    assert a+r <= 29
    return whole(Z4*T.final4(a, r))


def cross(j, d, a, r):
    if j < 36:
        div = 1 << (35-j)
        base, polynomial = T.factors(36)[j][d]

        def term(q):
            z = polynomial//base**q % base
            b = r+q
            u = 256*end8(a+1, b) + (div-1)*(256*end8(a, b)+end8(a, b+1))
            return z*1024**(d-q)*u

        numerator = T.UNIT*factorial(d)*sum(term(q) for q in range(d+1))
        return numerator, 2*1024**d*div*256*Z8
    x, y = (whole(4*v) for v in T.pair(j, d))
    if j < 40:
        return T.UNIT*(x*end4(a, r)+y*end4(a+1, r)), 4*Z4
    values = T.G.invoices()
    return (T.UNIT*(x*values.get((a, r), 0)+y*values.get((a+1, r), 0)),
            4*T.G.INVOICE_DEN)


def main():
    count = Counter()
    for j in range(32, 44):
        bits = 0
        for d in T.degrees(j):
            for a in range(29-d):
                for r in range(29-d-a):
                    v = T.level(j, d, a, r)
                    z = quantized(v, 16) if v else 0
                    x, y = cross(j, d, a, r)
                    assert 0 <= x <= y*z and (x+y-1)//y == v
                    bits = max(bits, x.bit_length(), (y*z).bit_length())
                    count[j] += 1
        print(j, count[j], bits, flush=True)
    print("Levels", sum(count.values()))
    assert sum(count.values()) == 22_761


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
