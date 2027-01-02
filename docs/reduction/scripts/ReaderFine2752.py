"""Check the factored mask sums at the five short LateDirect columns."""
from pathlib import Path
import sys
import subprocess
from math import perm
from itertools import product
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderMoment2752 import profiles, offers, stream, field
table = subprocess.check_output(['git', 'show', 'b8ee8499f:src/LateDirectTables.lean']).decode().split('def detailTable')[1].split('def poolTable')[0]
headers, body = map(stream, table.split('body j :='))
R = 1 << 224
B = R ** 11


def read(pos, j):
    h = field(headers, 28, pos)
    a = h >> 5 & 31
    if not a <= j < a + (h & 31):
        return 0
    u = field(body, 21, (h >> 10) + (j - a))
    q = u >> 11
    return u if q < 2 else 2048 + (u & 2047) << q - 1


def points(rows, n, t, s):
    for mass, q, a, b, C in rows:
        os = offers(q, n, t, C, R, False)
        alt = offers(q, n, t, C, R, True)

        def terms(z):
            return (sum(z[s:2]), sum(z[max(s, 2):]))

        def reserve(r):
            return 128 * n * (16 * n + os[r]) if r >= s else 0

        def axis(r):
            return (-2, reserve(r)) if q[r - 1] < t else (2, 0)
        yield (mass, q[3] < t, a + b * R, terms(os), terms(alt), reserve(0), axis(1), axis(2), axis(3))


def check(xs, f, e, l, i, stats):
    d = e + l
    K = 10 - d
    acc = [[[0] * (K + 1) for _ in range(2)] for _ in range(3)]
    for nr, (mass, inside, C, (p, h), (p1, h1), r0, (a, b), (c, g), (u, v)) in enumerate(xs):
        if i and (not r0):
            continue

        def val(x, y, j):
            return perm(y, j) * x ** (y - j) if j <= y else 0
        low = (r0 if i else 2) * (a * val(p, e, 2 * i) + b * val(p, e, 2 * i + 2))
        high = c * u * h ** l + (c * v + g * u) * val(h, l, 2) + g * v * val(h, l, 4)
        base = 0 if i else 2 * a * c * u
        off = base * p ** e * h ** l
        on = base * p1 ** e * h1 ** l
        tags = [4 * on, 2 * (off - on), low * high - off]
        if nr % 97 == 0:
            brute = [0, 0, 0]
            for x, y, z in product(range(2), repeat=3):
                mult = (r0 if i else 2) * (a, b)[x] * (c, g)[y] * (u, v)[z]
                term = mult * val(p, e, 2 * (i + x)) * val(h, l, 2 * (y + z))
                if i or x or y or z:
                    brute[2] += term
                else:
                    alt = mult * p1 ** e * h1 ** l
                    brute[0] += 4 * alt
                    brute[1] += 2 * (term - alt)
            assert tags == brute
        for j, z in enumerate(tags):
            if not z:
                continue
            term = z * mass
            arr = acc[j][int(inside)]
            for k in range(K + 1):
                arr[k] += term
                if not C or k == K:
                    break
                stats['products'] += 1
                term *= C
    for o, k in product(range(2), range(K + 1)):
        values = [y[k] if o else x[k] - y[k] for x, y in acc]
        assert all((0 <= z < B for z in values)), (f, e, l, i, o, k, [z.bit_length() if z >= 0 else -z.bit_length() for z in values])
        j = k + d
        rank = j * (j + 1) * (j + 2) // 6 + d * (d + 1) // 2 + e
        pos = 8 * (29 + 286 * (f - 1) + rank) + 2 * (2 * i + o)
        for m in range(j + 1):
            z0, z1, z2 = [z >> 224 * m & R - 1 for z in values]
            assert z0 <= read(pos, m) and z1 + z2 <= read(pos + 1, m), (f, e, l, i, o, k, m)
            stats['checks'] += 2
        stats['fields'] += 3
f = 0
for name, n, c, starts in [('second', 255, 6, [3, 2, 1]), ('middle', 1445, 8, [0]), ('last', 2025, 7, [0])]:
    rows = list(profiles(name, n, c))
    for s in starts:
        f += 1
        xs = list(points(rows, n, c + 1, s))
        stats = Counter()
        for d in range(11):
            for e, i in product(range(d + 1), range(2)):
                check(xs, f, e, d - e, i, stats)
        assert stats['checks'] == 19448 and stats['fields'] == 3432
        print(f, stats)
