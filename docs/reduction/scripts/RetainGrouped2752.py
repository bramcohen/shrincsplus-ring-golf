"""Integer checks of the mark transfer and sums of the grouped trial endpoints."""
from fractions import Fraction
from functools import cache
from math import ceil, perm
from pathlib import Path
import sys


@cache
def rates(n, g, m):
    """Largest n rates among g bonuses (m marked), padded by ones."""
    row = [1]
    for i in range(n):
        w = 4 if i < m else 2 if i < g else 1
        row = [x + w * y for x, y in zip(row + [0], [0] + row)]
    return row


def transfers():
    count = 0
    for n in range(29):
        for g in range(29):
            for m in range(min(g, 2) + 1):
                for marked in range(2):
                    if not (0 <= m - marked <= g - 1):
                        continue
                    before = rates(n, g, m)
                    after = rates(n, g - 1, m - marked)
                    factor = 2 << marked
                    assert all(x <= factor * y for x, y in zip(before, after))
                    count += len(before)
    print("single deletions by degree", count)


def contraction(q, k, j, d, b):
    """Compare the radix formula and direct shifts on dense synthetic data."""
    h, p, length = j + b, d - b, q - k - d
    prices = [[(i + 2) * (c + 1) for i in range(q - c + 1)]
              if c < 6 else [1] + [0] * (q - c) for c in range(min(h, 6) + 1)]
    fees = [[(s + 2) * (y + 3) for y in range(s + p + 1)] for s in range(k - j + 1)]

    def evaluate(x):
        left = sum((l + 1) * (1 + x)**(length - l) * (1 + 4*x)**l
                   for l in range(length + 1))
        right = sum((c + 3) * (1 + 8*x)**(h - c)
                    * sum(a * (2048*x)**(q - i) for i, a in enumerate(row))
                    for c, row in enumerate(prices))
        fee = sum(perm(k - j, s) * (1 + 4*x)**(k - j - s)
                  * sum(a * (2048*x)**y for y, a in enumerate(row))
                  for s, row in enumerate(fees))
        return left * right * fee

    radix = 1 << evaluate(1).bit_length()
    packed = evaluate(radix) // radix**q % radix
    direct = 0
    for l in range(length + 1):
        for c, row in enumerate(prices):
            for s, fee in enumerate(fees):
                values = [a * 2048**(q - i) for i, a in enumerate(row)]
                for rate in [1]*(length-l) + [4]*(k-j-s+l) + [8]*(h-c):
                    values = [x + rate*y for x, y in zip(values, values[1:])]
                assert len(values) == len(fee)
                dot = sum(x*y*2048**i for i, (x, y) in enumerate(zip(values, fee)))
                direct += (l + 1) * (c + 3) * perm(k - j, s) * dot
    assert direct == packed


def examples():
    count = 0
    for q in range(3, 29):
        for k in range(q + 1):
            j = (q * 7 + k * 3) % (k + 1)
            d = (q * 11 + k * 5) % (q - k + 1)
            b = (q + k * 7) % (min(d, 25) + 1)
            contraction(q, k, j, d, b)
            count += 1
    print("packed products", count)


def total(path):
    rows = path.read_text().splitlines()
    assert len(rows) == 26
    data = []
    for q, row in enumerate(rows, 3):
        number, small, large, upper = row.split()
        assert int(number) == q
        a, b, c = (Fraction(float.fromhex(t)) for t in [small, large, upper])
        assert a >= 0 and b >= 0 and a + b <= c
        data.append((a, b, c))
    print("upward millionths by subtotal", *(ceil(sum(v) * 10**6) for v in zip(*data)))
    direct = sum(ceil(row[2] * 10**6) for row in data)
    before = 1000 * direct + 103713903664
    print("direct, pre-fee, with fee in billionths", 1000 * direct, before, before + 123000000)
    assert before <= 1134 * 10**9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    transfers()
    examples()
    if len(sys.argv) == 2:
        total(Path(sys.argv[1]))
