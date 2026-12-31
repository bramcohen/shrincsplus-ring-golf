"""Check the marked end-word identity after clearing the ordering divisor."""
from collections import Counter
from itertools import product
from math import comb


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i+j] += a*b
    return result


def transform(law, s):
    return [sum(row[i] for m, row in enumerate(law) if m & s == s) for i in (0, 1)]


def push(rows, choices):
    result = Counter()
    for (mask, surv, marks), mass in rows.items():
        for flag, law in enumerate(choices):
            for m, row in enumerate(law):
                for i, y in enumerate(row):
                    result[mask & m, surv+i, marks+flag] += mass*y
    return result


def verify(a, b, c, max_k=4, max_n=6, fee=17):
    centers = Counter({(15, 0, 0): fee})
    for k in range(max_k+1):
        rows = centers
        for n in range(max_n+1):
            for r in range(n+2):
                fields = []
                for s in range(16):
                    poly = [fee*comb(n, r)]
                    for law in [a]*k + [b]*(n-r) + [c]*r:
                        poly = multiply(poly, transform(law, s))
                    fields.append(poly)
                for m in range(16):
                    for i in range(k+n+1):
                        x = sum((-1)**((s ^ m).bit_count()) * fields[s][i]
                                for s in range(16) if s & m == m)
                        assert rows[m, i, r] == x
            rows = push(rows, [b, c])
        centers = push(centers, [a])


def project_words():
    words = [w for w in product(range(8), repeat=4) if sum(w) == 12]
    assert len(words) == 315
    weights = [(i+1)*2025//315-i*2025//315 for i in range(315)]
    tier = 2**128-59
    for w, fee in zip(words, weights):
        law = Counter()
        for v, weight in zip(words, weights):
            law[sum(1 << j for j in range(4) if v[j] < w[j])] += weight
        assert sum(law.values()) == 2025
        live = [[[0, 0] for _ in range(16)] for _ in range(5)]
        for start in range(5):
            for end in range(start, 5):
                for m, weight in law.items():
                    mask = sum(1 << j for j in range(4)
                               if j < start or end < j or (j < end and m & (1 << j)))
                    length = min(4, end+1)-start
                    live[start][mask][int(end == 4)] += weight << (4-length)
            assert sum(map(sum, live[start])) == 16*2025
        # Unpaid guard word at cut 36, age zero, exponent 8.
        fresh = [[[0, 0] for _ in range(16)] for _ in range(2)]
        for j in range(4):
            plain = 15 ^ (1 << j)
            for flag, price in enumerate((tier, (tier+(1 << (4+j))-1) >> (4+j))):
                f = fresh[flag]
                f[plain][0] += price*16*2025
                for m, weight in law.items():
                    f[15 if m & (1 << j) else plain][0] += price*16*weight
                for m, row in enumerate(live[j+1]):
                    for i, count in enumerate(row):
                        f[m][i] += price*count
        verify(live[0], *fresh, max_k=1, max_n=2, fee=fee)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for modulus in (2, 101):
        verify(*[[(i*d % modulus, (i*i+d) % modulus) for i in range(16)]
                 for d in (3, 5, 7)])
    project_words()
    print('marked word identities passed')
