"""Minimize a cover while retaining incoming centers."""
from itertools import product


def check():
    cases = 0
    for bits in product(range(4), repeat=4):
        def covers(sub):
            a = b = False
            for j in sub:
                a |= bool(bits[j] & 1)
                b |= bool(bits[j] & 2)
            return a and b

        sets = [frozenset(i for i in range(4) if m >> i & 1) for m in range(16)]
        possible = [s for s in sets if covers(s)]
        if not possible:
            continue
        old = min(possible, key=len)
        for incoming in sets:
            best = min((s for s in possible if incoming <= s <= old | incoming), key=len)
            assert incoming <= best and all(not covers(best - {i}) for i in best - incoming)
            minimal = min((s for s in possible if s <= best), key=len)
            assert best - incoming <= minimal
            cases += 1
    print(cases, "forced selections checked")


if __name__ == "__main__":
    check()
