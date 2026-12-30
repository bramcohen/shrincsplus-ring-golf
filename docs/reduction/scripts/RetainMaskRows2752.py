"""Count inner mask positions across triangular terminal inputs, without prices."""
from itertools import product


def counts(q):
    floor = 2 if q <= 7 else int(q <= 19)
    baseline = tests = active = 0
    # Use all three distinct input modes and count each (k,E,L) once.
    for c in range(q - floor + 1):
        for n in range(c + 1):
            pairs = n + 1
            baseline += pairs * 3 * 4 * 16 * (c + 1)
            tests += pairs * 3 * 4 * 16
            for (inc, first), d, m in product(((0, True), (0, False), (1, False)), range(4), range(16)):
                if not (m >> d) & 1:
                    continue
                r = (m % (1 << d)).bit_count() + inc
                if (first and not r) or not 2 * r <= n < 26 + 2 * r:
                    continue
                threshold = floor + (m >> (d + 1)).bit_count() if floor else 0
                if threshold <= q - c:
                    active += pairs * (c - r + 1)
    return baseline, tests, active


if __name__ == "__main__":
    for load in range(6, 29):
        print(load, *counts(load))
