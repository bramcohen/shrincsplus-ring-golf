"""Project a joint event to rank tests and its residual guard."""
from itertools import product


def check():
    cases = 0
    for mask in range(16):
        for free in (False, True):
            for enabled in range(4):
                rows = [(a, b, c, d, z) for a, b, c, d, z in product(range(2), repeat=5)
                        if (free or a == mask & 1) and b == mask >> 1 & 1
                        and c == mask >> 2 & 1 and d == mask >> 3
                        and enabled >> z & 1 and (a or not z)]
                guard = {row[-1] for row in rows}
                assert len(rows) <= (2 if free else 1) * len(guard)
                cases += 1
    print(cases, "rank projections checked")


if __name__ == "__main__":
    check()
