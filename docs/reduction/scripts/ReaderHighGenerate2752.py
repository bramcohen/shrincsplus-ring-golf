"""Compare all paired low high-profile restore pairs with the shared zero-k envelope."""
import re, subprocess, math
from hashlib import sha256
from functools import cache
from itertools import product
L = 384
Y = 1 << L


def fall(n, k):
    return math.perm(n, k)


@cache
def charges(d, e, i):
    p = [0] * 3
    for v in (0, 1):
        slot = [(32 if not v else 0) + 32 + (Y - 1) * (2 << j) for j in range(4)]
        U = sum(slot[:2])
        V = sum(slot[2:])
        for a, c, r in product(range(2), repeat=3):
            h, l = (2 * (i + a), 2 * (c + r))
            fee = fall(d - e, l) * fall(e, h)
            if not fee:
                continue
            seats = math.prod((128 * (16 + s) if active else 2 for s, active in zip(slot, [i, a, c, r])))
            z = fee * V ** (d - e - l) * U ** (e - h) * seats
            if i or a or c or r:
                p[2] += z
            else:
                p[0] += 8 * v * z
                p[1] += 4 * (1 - 2 * v) * z
    return p


@cache
def envelope(k, d, i):
    out = [0] * (3 * (k + d + 1))
    for e in range(d + 1):
        for t, p in enumerate(charges(d, e, i)):
            z = (15 + Y) ** k * p
            for j in range(k + d + 1):
                out[3 * j + t] = max(out[3 * j + t], z & Y - 1)
                z >>= L
            assert not z
    return out


def rows():
    for q, b in product([17, 28], [7, 9]):
        path = f'315d20a4c:src/Uniform2754PairedLowProfile{q}B{b}Closed2752.lean'
        src = subprocess.check_output(['git', 'show', path]).decode()
        for line in src.splitlines():
            if '=> restore ' not in line:
                continue
            vals = line.split('=> restore ')
            k, d, i = vals[0].split('| ')[1].strip().split(',')
            k, d, i = (int(k), int(d), int(i == 'true'))
            s, n, g, w, m, z = map(lambda val: int(val, 0), vals[1].split())
            assert s == 365 + 20 * (k + d) and n == 3 * (k + d + 1)
            actual = []
            for j in range(n):
                if m >> j & 1:
                    actual.append(g * (z % (1 << w)))
                    z >>= w
                else:
                    actual.append(0)
            assert not z
            yield (q, b, k, d, i, actual, s, len(line.encode()) + 1)


def packed(a, s):
    p = 0
    for v in reversed(a):
        p = (p << 2 * s) + v
    return p


def audit():
    digest = sha256()
    keys = set()
    seen = set()
    total = size = raw = 0
    for q, b, k, d, i, a, s, nbytes in rows():
        assert (q, b, k, d, i) not in keys
        keys.add((q, b, k, d, i))
        seen.add((d, i))
        size += nbytes
        r = (1445 if b == 7 else 2025) ** (k + d + 1)
        X = 1 << s
        v = envelope(0, d, i)
        A = 2 * r * 16 ** k * sum(v)
        P = r * (1 + X) * (15 + X ** 6) ** k * packed(v, s)
        assert A == 2 * sum(a) and P == (1 + X) * packed(a, s)
        assert all((x < X for x in a))
        total += len(a)
        raw += (P.bit_length() + 7) // 8
        digest.update(f'{q} {b} {k} {d} {i} {hex(A)} {hex(P)}\n'.encode())
    expected = {(q, b, k, d, i) for q, b in product((17, 28), (7, 9)) for k in range(6) for d in range(8, q + 1) for i in (0, 1) if (q == 17 or k + d > 17) and k + d <= q}
    assert keys == expected
    print('pairs fields data_bytes binary_P_bytes', len(keys), total, size, raw)
    print('bases entries max_bits', len(seen), sum((len(envelope(0, d, i)) for d, i in seen)), max((z.bit_length() for d, i in seen for z in envelope(0, d, i))))
    print('claims fields', sum((3 * (d + 1) for d, i in seen)), sum((3 * (d + 1) ** 2 for d, i in seen)))
    print(digest.hexdigest())
if __name__ == '__main__':
    audit()
