"""Reconstruct each FullLow key tree from the six Dense planes."""
from itertools import product
from functools import cache
import re
import subprocess
from hashlib import sha256


def read(m):
    return subprocess.check_output(['git', 'show', '315d20a4c:src/' + m + '.lean']).decode()


@cache
def plane(b):
    name, n, r = {0: ('top', 8, 255), 1: ('second', 7, 255), 2: ('middle', 9, 1445), 8: ('last', 8, 2025)}[b]
    words = int(re.search('def ' + name + ' : Nat := (0x[0-9a-f]+)', read('Alias29Alphabet'))[1], 16)
    points = list(product(range(n + 1), repeat=4))
    a = {p: 0 for p in points}
    for i in range(r):
        p = tuple((1 + (words >> 16 * i + 4 * j & 15) for j in range(4)))
        a[p] += 1
    for j in range(4):
        for p in points:
            if p[j]:
                a[p] += a[p[:j] + (p[j] - 1,) + p[j + 1:]]
    assert a[n, n, n, n] == r
    d = a.copy()
    for j in range(4):
        for p in points:
            if p[j] < n:
                d[p] -= d[p[:j] + (p[j] + 1,) + p[j + 1:]]
    return (n, a, [p for p, v in d.items() if v])


def generate(b, start):
    n, a, points = plane(b)
    for p in points:

        def cnt(lo, hi, visit):
            if visit < 4 and p[visit] < n:
                return 0
            return a[tuple((p[t] if lo <= t < hi else n for t in range(4)))]
        quad = [0] * 4
        for j in range(5):
            quad[int(j == 4)] += cnt(0, j, j) * (1 if j == 4 else 2 ** (3 - j))
        for i in range(start, 4):
            quad[2] += 8 * (cnt(0, 0, i) + cnt(i, i + 1, 4))
            for j in range(i + 1, 5):
                quad[2 + int(j == 4)] += cnt(i + 1, j, j) * (2 ** i if j == 4 else 2 ** (3 - j + i))
        assert max(quad) < 1 << 18
        yield sum((v << 18 * j for j, v in enumerate(quad)))


def tree(xs):
    if len(xs) == 1:
        x = xs[0]
        q = [x] + [0] * 3 if x >= 1 << 72 else [(x >> 18 * j) % (1 << 18) for j in range(4)]
        return '(.leaf ' + ' '.join(map(hex, q)) + ')'
    n = len(xs) // 2
    return '(.node ' + hex(xs[n]) + ' ' + tree(xs[:n]) + ' ' + tree(xs[n:]) + ')'


def audit():
    text = read('Uniform2752FinalPProductFullLowDefs')
    total = 0
    digest = sha256()
    for shape, (b, start, h) in enumerate([(0, 4, 9), (1, 3, 9), (1, 2, 10), (1, 1, 11), (2, 0, 12), (8, 0, 11)]):
        keys = sorted(set(generate(b, start)))
        assert len(keys) <= 2 ** h
        slots = read(f'Uniform2754SmallBuilt{shape}')
        side = plane(b)[0] + 1
        width = {1: 16, 2: 32, 3: 64}.get(shape, 16)
        pairs = {p[:2] for p in plane(b)[2]}
        assert '| _, _ => 0' in slots
        assert slots.count('eval% packedPlane') == len(pairs)
        for x, y in pairs:
            assert f'| {x}, {y} => eval% packedPlane {width} {b} {side} {x} {y}\n' in slots
        m = len(keys)
        keys.extend(((1 << 72) + i for i in range(2 ** h - m)))
        t = tree(keys)
        old = text.split(f'def kt{shape} : KeyTree :=')[1].split('set_option')[0].strip()
        total += len(old.encode())
        norm = ' '.join(old.split())
        print(shape, m, len(old.encode()), len(t), norm == t)
        assert norm == t
        digest.update((t + '\n').encode())
    print(total, digest.hexdigest())
if __name__ == '__main__':
    audit()
