"""Reconstruct seed rows from the alphabet and compare with the integrated seed."""
import hashlib
import re
import subprocess

assert __debug__

def text(n):
    return subprocess.check_output(['git', 'show', '07cc29e1e:src/' + n + '.lean'], text=True)
src = text('Alias29Alphabet')
seed = text('Uniform2754SmallSeed')

def read(line):
    if line == '0x0':
        return 0
    if line == 'reusedWord0':
        line = seed.split('def data')[0]
    n, z = re.search('read 192 (\\d+) 0x([0-9a-f]+)', line).groups()
    z = int(z, 16)
    v = out = 0
    for j in range(int(n)):
        z, t = divmod(z, 4)
        if t == 3:
            z, w = divmod(z, 256)
            z, v = divmod(z, 1 << w)
        elif t < 2:
            v = t << 48
        out += v << 192 * j
    assert not z
    return out
old = {(int(s), int(k)): read(line) for s, k, line in re.findall('^ \\| (\\d+), (\\d+) => (.+)$', seed, re.M)}
h = hashlib.sha256()
for s, name in enumerate('top second second second middle last'.split()):
    L = [9, 8, 8, 8, 10, 9][s]
    z = int(re.search('def ' + name + ' : Nat := (0x[0-9a-f]+)', src)[1], 16)
    n = L ** 4
    a = [0] * n
    for i in range([255, 255, 255, 255, 1445, 2025][s]):
        a[sum(((1 + (z >> 16 * i + 4 * j) % 16) * L ** j for j in range(4)))] += 1
    for j in range(4):
        d = L ** j
        for i in range(n):
            if i // d % L:
                a[i] += a[i - d]
    w = a.copy()
    for j in range(4):
        d = L ** j
        for i in range(n):
            if i // d % L < L - 1:
                w[i] -= w[i + d]
    v = [0] * 81
    for p, t in enumerate(w):
        if not t:
            continue

        def q(l, r, f):
            if f < 4 and p // L ** f % L != L - 1:
                return 0
            return a[n - 1 - (n - 1 - p) // L ** l % L ** (r - l) * L ** l]

        def b(l, r):
            return q(l, r, r) << (l if r == 4 else 3 + l - r)
        x = sum((b(0, j) for j in range(4))) + (b(0, 4) << 256)
        y = 0
        for i in range(max(0, 4 - s), 4):
            y += 8 * (q(0, 0, i) + q(i, i + 1, 4)) + sum((b(i + 1, j) // 2 for j in range(i + 1, 4))) + (b(i + 1, 4) // 2 << 256)
        for k in range(9):
            u = t
            for m in range(9 - k):
                v[9 * k + m] += u
                u *= y
            t *= x
    for k in range(9):
        z = 0
        for m in range(9 - k):
            u = v[9 * k + m]
            for i in range(k + m + 1):
                u, c = divmod(u, 1 << 256)
                assert c < 1 << 192
                z += c << 192 * (9 * m + i)
            assert not u
        assert z == old[s, k]
        h.update(f'{s} {k} {z:x}\n'.encode())
    print(s, sum((bool(x) for x in w)))
print(h.hexdigest())
