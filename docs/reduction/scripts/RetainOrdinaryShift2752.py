"""Compare shift recurrences with the evaluated ordinary gate."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainOrdinaryGate2752 import oldest, scale
from RetainForward2752 import refined


def shifted(q, bits, s, num, masses, y, ty):
    def act(x, early, late):
        return x + ((early * x) << bits) + ((late * x) << (bits * (q + 1)))

    def h(f):
        if not f:
            return 0
        p, v = 1, f[0]
        for x in f[1:]:
            p = act(p, 2 * s, 2 * s)
            v = act(v, num, num) + p * x
        return v

    a, b, c = [], [], []
    for z, row in enumerate(masses):
        a.append(sum(row))
        if z:
            b.append(2 * s * (row[1] + (3 if z == 1 else 4) * row[2] + 3 * row[3]))
        if z >= 2:
            c.append(12 * s**2 * row[2])
    v = h(a) + (h(b) << bits) + (h(c) << (2 * bits))
    count = min(y, 2 if ty == 3 else ty)
    bonus = int(ty in (2, 3))
    for j in [1] * (y - count) + [1 if ty == 3 else 2] * (count - bonus) + [4] * bonus:
        v = act(v, 8 * s if j == 4 else 0, 2 * j * s)
    return v


def check(q):
    count = 0
    for u, step in ((16, 2), (32, 3), (64, 4), (16, 7)):
        den, num = scale(u, step)
        s = den // 4096
        for y in range(q + 1):
            masses = [[(1 << (4*z+t+80)) + 3*z+t for t in range(4 if z else 1)]
                      for z in range(q - y + 1)]
            bits = 16 * q
            E, L = 1 << bits, 1 << (bits * (q + 1))
            v = oldest(s, num, E, L, masses)
            for ty in range(4 if y else 1):
                assert shifted(q, bits, s, num, masses, y, ty) == v * refined(u, step, y, y, 0, ty, 0, q)
                count += 1
    print(q, count, "shifted words")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(6)
    check(14)
