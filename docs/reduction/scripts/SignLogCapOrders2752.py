"""Exhaust a small model of the alternating discovery order."""
from itertools import product


def draws(left, right, accept, width):
    seen = ([], [])
    out = []
    for i in range(width):
        for side, stream in enumerate((left, right)):
            if i >= len(stream):
                continue
            x = stream[i]
            for y in seen[1-side]:
                pair = (y, x) if side else (x, y)
                if accept(*pair):
                    out.append(pair)
            seen[side].append(x)
    return out


def check():
    cases = 0
    for nl, nr, mod in product(range(7), range(7), range(1, 5)):
        left, right = range(nl), range(nr)
        pred = lambda a, b: (a+b) % mod == 0
        for old in range(7):
            first = draws(left, right, pred, old)
            for width in range(old, 7):
                seq = draws(left, right, pred, width)
                assert len(seq) == len(set(seq))
                assert seq[:len(first)] == first
                for n in range(len(first)+1):
                    for cap in (n, n+3, n+7):
                        order = seq[:cap]
                        assert order[:n] == first[:n]
                        assert n <= len(order) <= cap
                        assert (len(order) < cap) == (len(seq) < cap)
                        cases += 1
    print(cases, "prefix and cap checks")


if __name__ == "__main__":
    check()
