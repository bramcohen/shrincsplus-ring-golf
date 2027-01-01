"""Reconstruct level vectors from child levels, checking all decoded prices."""
import re
import subprocess
from hashlib import sha256
from math import comb


def pair_rows():
    # Count equal pairs by the numbers x,y assigned to the last bucket.
    mask = (1 << 368 * 80) - 1
    old = {(0, 0): 1}
    result = {}
    for r in range(1, 17):
        nxt = {}
        for n in range(46):
            for m in range(n + 1):
                a = 0
                for x in range(n + 1):
                    f = comb(n, x)
                    for y in range(m + 1 if x == 0 else min(m + 1, 79 // x + 1)):
                        a += old.get((n - x, m - y), 0) * f * comb(m, y) << 368 * x * y
                nxt[n, m] = nxt[m, n] = a & mask
        old = nxt
        if r in (4, 8, 16):
            rows = []
            for t in range(2, {4: 41, 8: 61, 16: 91}[r]):
                w = old[(t + 1) // 2, t // 2]
                denom = r ** t
                cumulative = 0
                row = []
                for j in range(80):
                    cumulative += w % 2 ** 368
                    w >>= 368
                    row.append((cumulative * 2 ** 20 + denom - 1) // denom)
                rows.append(row)
            result[r.bit_length() - 1] = rows
    return result

S = 2 ** 64


def read(n, z):
    x = y = S
    out = []
    for i in range(n):
        if not i % 8:
            w = z % 128
            z >>= 7
        e = z % 2 ** w
        z >>= w
        d = e // 2 if e % 2 == 0 else -(e // 2 + 1)
        x, y = (2 * x + d - y, x)
        assert x >= 0
        out.append(x)
    assert not z
    return out

vs = []
for m in [f'Alias29Diff{i}' for i in range(8)] + [f'Uniform2754V{i}' for i in range(4, 7)]:
    b = subprocess.check_output(['git', 'show', '315d20a4c:src/' + m + '.lean']).decode()
    for name, n, z in re.findall('def (\\w+) : List Nat := eval% ShrinkCostDiff2752.read (\\d+) (0x[0-9a-f]+)', b):
        vs.append((m, name, read(int(n), int(z, 16)), len(z) - 2))
W = 2 ** 32


def full(v):
    out = [S]
    t = k = 1
    for a in v:
        out.extend([a] * k)
        k = max(1, t // 200)
        t += k
    return out


def up(a, b):
    return a * b // S + 1


def grid(z, C, A, B):
    assert min(len(A), len(B)) > C > 0
    x = up(z, z)
    for j in range(1, C + 1):
        yield (j * j, up(up(x, A[j]), B[j]))
        if j < C:
            x = up(x, z)
            yield (j * (j + 1), up(up(x, A[j + 1]), B[j]))
            x = up(x, z)


def regen(z, b, C, A, B, count):
    G = list(grid(z, C, A, B))
    cs = []
    nxt = 2
    for s, pair in enumerate(G, 2):
        if s == nxt:
            cs.append(pair)
            nxt = s + 1 + s // 48
    c = 1 << b
    M = {2: 401, 3: 901, 4: 2026}.get(b, 0)
    T = 1
    lo = hi = ops = 0
    prev = S
    for i in range(count):
        X = (T - 1) * c
        thr = X + X // 8 + 16 * c + M
        while lo < len(G) and G[lo][0] <= X:
            lo += 1
        while hi < len(cs) and cs[hi][0] <= thr:
            hi += 1
        pc = cs[hi][0] if hi < len(cs) else S
        q = W
        acc = 0
        rs = table.get(b, []) if T <= 80 else []
        start = 0 if rs else lo
        for j in range(start, len(G)):
            p, g = G[j]
            if p >= pc:
                break
            if p <= X:
                t = W
            else:
                w = p * (c - 1)
                t = w * W // (w + (p - X) ** 2) + 1
            ops += 1
            if t < q:
                acc += g * (q - t)
                q = t
            if j < len(rs):
                t = rs[j][T - 1] * 4096
                if t < q:
                    acc += g * (q - t)
                    q = t
        for p, g in cs[hi:]:
            w = p * (c - 1)
            t = w * W // (w + (p - X) ** 2) + 1
            ops += 1
            if t < q:
                acc += g * (q - t)
                q = t
        acc += G[-1][1] * q
        prev = max(prev, (acc + W - 1) // W)
        yield (prev, ops)
        T += max(1, T // 200)


def audit():
    dct = {}
    digest = sha256()
    costs = []
    total = digits = points = 0
    for m, n, a, l in vs:
        if n == 'owners':
            dct[m, n] = a
            continue
        text = subprocess.check_output(['git', 'show', '315d20a4c:src/' + m + '.lean']).decode()
        expr = re.search(': lev (\\d+) (\\d+) (\\d+) (.*) ' + n + ' = true', text)
        z, b, c = map(int, expr.groups()[:3])

        def child(r):
            if r == 'tips':
                return [S] * int(re.search('def tips := List.replicate (\\d+) S', text)[1])
            if r == 'owners':
                return dct[m, r]
            return full(dct[m, r])
        A, B = map(child, re.findall('tips|owners|v\\d+', expr[4]))
        made, work = zip(*regen(z, b, c, A, B, len(a)))
        assert list(made) == a, (m, n)
        dct[m, n] = list(made)
        costs.append((l, work[-1]))
        total += len(a)
        digits += l
        points += work[-1]
        digest.update(f'{m} {n} {a}\n'.encode())
        print(m, n, len(a), l, work[-1])
    print('levels entries digits visits', len(dct) - 3, total, digits, points)
    print(digest.hexdigest())
    assert digest.hexdigest() == '28ad265f6e32510e136e1f645558505d4c1c0ee070d32f43939552f6c002e734'
    for threshold in (0, 8, 10):
        kept = [(b, p) for b, p in costs if 100 * (b - 96) > threshold * p]
        print('threshold, vectors, digits, visits', threshold, len(kept), sum((b for b, p in kept)), sum((p for b, p in kept)))
if __name__ == '__main__':
    table = pair_rows()
    audit()
