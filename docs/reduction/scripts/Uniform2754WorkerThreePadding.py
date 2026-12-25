"""Audit the ordinary helper coupling and the residual row indices through load 29."""
from collections import Counter
from itertools import product


def draw(center, active, rank, atom):
    if center:
        return (True, False) if atom < 1024 else (rank, True)
    if active:
        return (atom < 2, atom == 1024)
    return (False, False)


def law(center, active, rank):
    if center:
        return Counter({(True, False): 1024, (rank, True): 1024})
    if active:
        return Counter({(True, False): 2, (False, True): 1, (False, False): 2045})
    return Counter({(False, False): 2048})


def coupling():
    total = 0
    for active, rank in product((False, True), repeat=2):
        for low, high in ((False, False), (False, True), (True, True)):
            a, b = Counter(), Counter()
            for u in range(2048):
                x = draw(low, active, rank, u)
                y = draw(high, active, rank, u)
                assert x[0] <= y[0] and x[1] <= y[1]
                a[x] += 1
                b[y] += 1
                total += 1
            assert a == law(low, active, rank)
            assert b == law(high, active, rank)
    return total


def slots():
    # A row below overflow uses c centers and as many away slots as are allowed.
    total = 0
    for q in range(30):
        for m, n in product(range(q + 1), repeat=2):
            for c in range(min(16, n) + 1):
                away = q - max(c, m)
                if n - c <= away:
                    assert n <= c + away <= q
                    total += 1
    return total


def residual():
    cases = overflow = fifteen = 0
    for q in range(30):
        for c in range(q + 1):
            for k in range(min(4, q) + 1):
                size = q - k
                for e in range(min(k, c, 1) + 1):
                    if c - e > size:
                        continue
                    index = 16 if c >= 16 else c - e
                    centers = size if index == 16 else min(index, size)
                    for n in range(c - e, size + 1):
                        assert 0 <= c - e <= n <= size
                        assert c - e <= centers <= size
                        if c < 16:
                            assert centers == c - e and n - centers <= size - centers
                        else:
                            assert centers == size
                            overflow += 1
                            fifteen += c - e == 15
                        cases += 1
    return cases, overflow, fifteen


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    print("coupled atoms", coupling())
    print("ordinary slot counts", slots())
    print("residual counts, overflow and fifteen", *residual())
