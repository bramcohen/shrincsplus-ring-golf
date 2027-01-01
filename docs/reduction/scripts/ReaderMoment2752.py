"""Check delayed packing in the five LateDirect pooled families."""
from itertools import product
from collections import Counter
import re
import subprocess
text = subprocess.check_output(['git', 'show', 'b8ee8499f:src/Alias29Alphabet.lean']).decode()


def profiles(name, n, cap):
    r = int(re.search('def ' + name + ' : Nat := (0x[0-9a-fA-F]+)', text)[1], 16)
    a = cap + 1
    pts = Counter()
    count = Counter()
    for i in range(n):
        t = tuple((r >> 16 * i + 4 * j & 15 for j in range(4)))
        assert max(t) <= cap
        pts.update(product(*[(d, a) for d in t]))
        count[tuple((d + 1 for d in t))] += 1
    grid = list(product(range(a + 1), repeat=4))
    for j in range(4):
        for t in grid:
            if t[j]:
                count[t] += count[t[:j] + (t[j] - 1,) + t[j + 1:]]
    assert count[a, a, a, a] == n
    assert max(pts.values()) < 65536 and sum(pts.values()) == 16 * n
    for (x, y, z, w), mass in pts.items():
        h = 8 * n * (x == a) + 4 * count[x, a, a, a] * (y == a) + 2 * count[x, y, a, a] * (z == a) + count[x, y, z, a] * (w == a)
        yield (mass, (x, y, z, w), h, count[x, y, z, w], count)
from math import prod, perm


def geom(z, m):
    return m + 1 if z == 1 else (z ** (m + 1) - 1) // (z - 1)


def offers(q, n, t, C, R, v):
    x, y, z, w = q
    saves = (C[x, t, t, t], C[t, y, t, t], C[t, t, z, t], C[t, t, t, w])
    a = 16 * n * (x == t) + 8 * n * (y == t) + 4 * C[t, y, t, t] * (z == t) + 2 * C[t, y, z, t] * (w == t) + 2 * C[t, y, z, w] * R
    b = 16 * n * (y == t) + 8 * n * (z == t) + 4 * C[t, t, z, t] * (w == t) + 4 * C[t, t, z, w] * R
    c = 16 * n * (z == t) + 8 * n * (w == t) + 8 * C[t, t, t, w] * R
    e = 16 * n * (w == t) + 16 * n * R
    return tuple((u + 32 * r * (not v) for u, r in zip((a, b, c, e), saves)))


def budget(n, t, C, s, d, i):
    tot = 0
    for tail in product(range(2), repeat=3):
        mask = (i,) + tail
        j = 2 * sum(mask)
        for v in range(1 if j else 2):
            os = offers((t,) * 4, n, t, C, 1, v)
            part = prod((2 if not bit else 128 * n * (16 * n + x) if r >= s else 0 for r, (x, bit) in enumerate(zip(os, mask))))
            tot += (1 if j else 2) * n * perm(d, j) * sum(os[s:]) ** max(0, d - j) * part
    return tot * geom(16 * n, 28 - d) + 1


def run(f, rows, n, t, s, d, i, R, T):
    L = 28 - d
    sums = [0, 0]
    moments = [[0] * (L + 1) for _ in range(2)]
    stats = Counter()
    for mass, q, a, b, C in rows:
        os = offers(q, n, t, C, R, False)
        u = sum(os[s:])
        v = sum(offers(q, n, t, C, R, True)[s:])

        def rem(x, j):
            return perm(d, j) * x ** max(0, d - j)
        j = 2 * i
        v0 = rem(u, j) if i else 2 * (rem(u, 0) + rem(v, 0))
        v1, v2, v3 = (rem(u, j + e) for e in (2, 4, 6))

        def res(r):
            return 128 * n * (16 * n + os[r]) if r >= s else 0

        def ax(r):
            return (-2, res(r)) if q[r - 1] < t else (2, 0)
        (a0, a1), (b0, b1), (c0, c1) = map(ax, (1, 2, 3))
        p = b0 * c0
        mid = b1 * c0 + b0 * c1
        r = b1 * c1
        h = mass * (res(0) if i else 2) * (a0 * (p * v0 + mid * v1 + r * v2) + a1 * (p * v1 + mid * v2 + r * v3))
        if not h:
            continue
        center = a + b * R
        inside = q[3] < t
        if T == 31:
            g = geom(T * center, L)
            sums[0] += (-h if inside else h) * g
            sums[1] += (h if inside else 0) * g
        if center and L:
            stats['nontrivial'] += 1
            stats['old'] += 1 + inside
            stats['products'] += L
        for k in range(L + 1):
            moments[int(inside)][k] += h
            if not center or k == L:
                break
            h *= center

    def pack(xs):
        z = 0
        for x in reversed(xs):
            z = z * T + x
        return z
    if T == 31:
        outside, inner = map(pack, moments)
        assert sums == [outside - inner, inner]
    else:
        for o, ms in enumerate([[x - y for x, y in zip(*moments)], moments[1]]):
            assert all((0 <= x < T for x in ms)), (f, d, i, o)
            for k, x in enumerate(ms):
                pos = 4 * 435 * (f - 1) + 4 * ((k + d) * (k + d + 1) // 2 + k) + 2 * i + o
                h = field(headers, 28, pos)
                a = h >> 5 & 31
                for j in range(k + d + 1):
                    u = field(body, 21, (h >> 10) + (j - a)) if a <= j < a + (h & 31) else 0
                    q = u >> 11
                    old = u if q < 2 else 2048 + (u & 2047) << q - 1
                    x, v = divmod(x, R)
                    assert v <= old, (f, d, i, o, k, j, v, old)
                    stats['checks'] += 1
                assert x == 0, (f, d, i, o, k, x.bit_length())
    return stats


def field(xs, w, j):
    return xs[j // 256] >> w * (j % 256) & (1 << w) - 1
table = subprocess.check_output(['git', 'show', 'b8ee8499f:src/LateDirectTables.lean']).decode().split('def poolTable')[1]


def stream(s):
    tokens = iter(re.findall('0x[0-9a-fA-F]+|(?<=j < )\\d+', s))
    values = []

    def walk():
        t = next(tokens)
        if t.startswith('0x'):
            values.append(int(t, 16))
        else:
            walk()
            assert int(t) == len(values)
            walk()
    walk()
    assert next(tokens, None) == None
    return values
headers, body = map(stream, table.split('body j :='))
assert len(headers) == 62 and len(body) == 447

if __name__ == '__main__':
    print('table', len(headers), len(body))
    f = 0
    for name, n, c, starts in [('second', 255, 6, [3, 2, 1]), ('middle', 1445, 8, [0]), ('last', 2025, 7, [0])]:
        rows = list(profiles(name, n, c))
        t = c + 1
        C = rows[0][-1]
        print(name, len(rows), len({(a, b) for _, _, a, b, _ in rows}))
        for s in starts:
            f += 1
            stats = Counter()
            for d, i in product(range(29), range(2)):
                run(f, rows, n, t, s, d, i, 17, 31)
                R = budget(n, t, C, s, d, i)
                stats.update(run(f, rows, n, t, s, d, i, R, R ** 29))
            assert stats['checks'] == 34220
            print(s, stats)
