"""The good component is a filtered run law. Both components sum to the full law."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial


def test():
    options = [(j, m, s) for j in range(4) for m, s in ((15, 1), (15 ^ (1 << j), 0))]
    count = 0
    for n in range(4):
        for avoid in range(8):
            d = Counter({(True, 15, 0): F(1)})
            for i in range(n):
                out = Counter()
                for (good, mask, live), w in d.items():
                    for j, m, s in options:
                        if m & avoid == avoid:
                            out[good and not ((avoid << 1) & (1 << j)), mask & m, live+s] += w/(i+1)
                d = out
            for M in range(16):
                if M & avoid != avoid:
                    continue
                direct = Counter()
                for rows in product(options, repeat=n):
                    mask, live, clean = 15, 0, True
                    for j, m, s in rows:
                        mask &= m
                        live += s
                        clean &= not ((avoid << 1) & (1 << j))
                    if mask == M:
                        direct[clean, live] += 1
                for i in range(n+1):
                    assert direct[True, i] == d[True, M, i]*factorial(n)
                    assert sum(d[g, M, i] for g in (True, False))*factorial(n) == sum(
                        direct[g, i] for g in (True, False))
                    count += 1
    print(count, "filtered and full run masses")


if __name__ == "__main__":
    test()
