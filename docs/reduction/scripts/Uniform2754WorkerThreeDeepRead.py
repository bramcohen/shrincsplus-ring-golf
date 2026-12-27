"""Independent range, address and accounting checks for WorkerThreeDeepRead.

No machine image or secret inputs. Run with Python 3.11+ and assertions.
"""

from collections import Counter
from fractions import Fraction


def cap(j):
    if j == 45:
        return 35
    if j == 44:
        return 11
    return (7, 6, 8, 8, 8, 8, 8, 8, 7, 7, 7)[j // 4]


def price():
    f = Fraction(1, 1 << 128)
    m, v = (Fraction(((1 << 64) + rho - 1) // rho, 1 << 185) for rho in [131, 135])
    c = (Fraction(256, 131) + Fraction(1, 1 << 51)) * f
    for g, h in [(f, 0), (m, m), (v, m), (f, v)]:
        assert 0 < g <= f and 0 <= h and g + h <= c
    assert f + m > c
    return (c - f - v) / f


def readback(q):
    low = q % (1 << 254)
    assert low % 256 == 231
    assert (low >> 45) % (1 << 27) == 0 and low >> 96 == 0
    return (
        (low >> 8) % (1 << 37),
        (low >> 90) % 64,
        (low >> 78) % 4096,
        (low >> 72) % 64 - 1,
        q >> 383,
        (q >> 254) % (1 << 129),
    )


def inventory(n):
    def width(j):
        return min(2049, n << (j + 1))

    p = (412 << 28) - 1  # Field boundary, independent of the width under test.
    mask = (1 << 129) - 1
    counts = Counter()
    for j in range(45, 1, -1):
        for i in range(width(j)):
            for e in range(cap(j), -1, -1):
                if j == 45 and e == 35:
                    kind = "seed"
                elif e == cap(j):
                    kind = "pair"
                    children = (2 * i % 2049, (2 * i + 1) % 2049)
                    assert children[0] != children[1] and max(children) < width(j + 1)
                else:
                    kind = {(45, 34): "low", (45, 33): "guard"}.get((j, e), "ordinary")
                counts[kind] += 1
                header = 231 + (p << 8) + ((1 + 64 * (j * 4096 + i) + e) << 72)
                q = header + (mask << 254) + (mask << 383)
                assert readback(q) == (p, j, i, e, mask, mask)
    assert counts["seed"] == counts["low"] == counts["guard"] == 2049
    assert counts["pair"] == sum(width(j) for j in range(2, 45))
    assert counts.total() == sum(width(j) * (cap(j) + 1) for j in range(2, 46))
    assert width(2) == 8 * n
    return counts


def fields(a, b):
    # Count independent ranges, including both depth-five profiles.
    d = 4 + a + b
    counts = Counter([0, 1, 2, 3, 138, 139])
    counts.update(range(4, 48))
    for layer, (start, size) in enumerate([(48, 21), (69, 22), (91, 21), (112, 22)]):
        counts.update(range(start, start + size))
        counts.update([134 + layer, 140 + layer])
    cursor = 180
    for size in [7 - b, 8, 9 - a, 8, d]:
        counts.update(range(cursor - size, cursor))
        cursor -= size
    assert cursor == 144 and counts == Counter(range(180))


def terminal():
    total = Counter()
    for a in range(12):
        for b in range(14):
            c = 22 - a - b
            if c < 0:
                continue
            cut = 13 + c
            degrees = list(reversed(range(cut)))
            assert b <= 13 <= cut <= 35 and 35 not in degrees
            assert (34 in degrees) == (cut == 35)
            assert (33 in degrees) == (cut >= 34)
            total[cut] += 1
    return (
        sum(k * v for k, v in total.items()),
        sum(total.values()),
        total[34],
        total[35],
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    for n, expected in [(16, 780143), (32, 793974), (64, 807293)]:
        counts = inventory(n)
        assert counts.total() == expected
        print(n, counts.total(), dict(counts))
    for a in (0, 1):
        for b in (0, 1):
            fields(a, b)
    print("four layouts of 180 fields, guard margin in f", price())
    print("terminal calls, cuts, at 34 and 35", *terminal())
