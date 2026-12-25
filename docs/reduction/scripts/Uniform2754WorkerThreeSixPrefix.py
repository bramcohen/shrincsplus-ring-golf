"""Replay WarmCore.Intake.Light.Setup and retain all marked prefix masses."""
from collections import Counter
from functools import cache
from itertools import product
from math import ceil, comb
import re

from Uniform2754WorkerThreeSixInputs import read, first_totals, J, T, WIDTHS, weight
from Uniform2754WorkerThreeSixRank import book

A = 1 << 500
L = 1 << 1024
D = 1 << 192
B = 1 << 560


def ceil_div(x, d):
    return (x + d - 1) // d


def rounded(x, d):
    """TraceQuote.encode followed by TraceCore.amount."""
    v = ceil_div(x * A, d)
    e = max(0, v.bit_length() - 25)
    return ceil_div(v, 1 << e) << e


@cache
def cube(u, b, l, n, t):
    assert 0 <= t <= n <= l <= 28
    rad = 255 if b == 1 else 1445
    k = l - n
    den = rad * (16 * rad) ** l * 4096**n
    values = []
    for f in (0, 2):
        data = book(u, b, f)
        positive = negative = 0
        for m, rows in enumerate(data):
            value = sum(
                freq * left**k * a ** (n - t) * h**t for freq, left, a, h in rows
            )
            if m.bit_count() % 2:
                negative += value
            else:
                positive += value
        a = []
        for i in range(l + 1):
            p = positive % B - negative % B
            a.append(p)
            positive //= B
            negative //= B
        assert positive == negative == 0
        values.append(a)
    out = {}
    for i, (v, w) in enumerate(zip(*values)):
        out[i, 0] = rounded(max(v, 0), den)
        out[i, 1] = 0 if i == l else rounded(max(w - v, 0), 2 * den)
    return out


@cache
def degree_rows(u, b, f, q):
    """Sum center^k times all early and late powers up to degree q."""
    bits = 19 * q + 18
    base = 1 << bits
    assert 16 * 1445 * (256 * 1445) ** q < base // 2
    signed = [[[0] * (q - t - i + 1) for i in range(q - t + 1)] for t in range(q + 1)]
    for m, rows in enumerate(book(u, b, f)):
        sign = (-1) ** m.bit_count()
        for freq, C, U, V in rows:
            c0, c1 = C % B, C // B
            u0, u1 = U % B, U // B
            v0, v1 = V % B, V // B
            assert max(c0 + c1, u0 + u1, v0 + v1) <= 256 * 1445
            w = sign * freq
            for block in signed:
                a = w
                for row in block:
                    z = a
                    row[0] += z
                    for k in range(1, len(row)):
                        z = c0 * z + ((c1 * z) << bits)
                        row[k] += z
                    a = u0 * a + ((u1 * a) << bits)
                w = v0 * w + ((v1 * w) << bits)
    out = {}
    for t, block in enumerate(signed):
        for i, row in enumerate(block):
            for k, packed in enumerate(row):
                l = t + i + k
                digits = []
                for _ in range(l + 1):
                    v = (packed + base // 2) % base - base // 2
                    digits.append(v)
                    packed = (packed - v) >> bits
                assert not packed
                out[l, t + i, t] = digits
    return out


@cache
def dense(u, b, q, l, n, t):
    rad = 255 if b == 1 else 1445
    den = rad * (16 * rad) ** l * 4096**n
    values = [degree_rows(u, b, f, q)[l, n, t] for f in (0, 2)]
    out = {}
    for i, (v, w) in enumerate(zip(*values)):
        out[i, 0] = rounded(max(v, 0), den)
        out[i, 1] = 0 if i == l else rounded(max(w - v, 0), 2 * den)
    return out


@cache
def marks(q):
    """The allMarked index in (lit, one, two, three, tag1, tag2, tag3) order."""
    return tuple(
        (k, i, g, c, f, a, h)
        for k in range(q + 1)
        for i in range(q + 1 - k)
        for g in range(q + 1 - k - i)
        for c in range(q + 1 - k - i - g)
        for f, a, h in product(*(range(1 + min(1, x)) for x in (i, g, c)))
    )


def setup(u):
    v = read(J + "LightSmall6")
    e, t = map(
        int,
        re.search(
            "def setupU%dQ6 : Setup := ⟨%d,6,(\\d+),(\\d+)," % (u, u), v
        ).groups(),
    )
    row = read(J + "LightSmallUse6to7").split("def settings6")[1].split("theorem")[0]
    pairs = re.findall(r"\(([0-9]+),([0-9]+)\)", row)
    assert len(pairs) == 3 and (e, t) == tuple(map(int, pairs[WIDTHS.index(u)]))
    return e, t


def boot(u, q, e, t):
    z = read(T + "Light")
    w = Counter()
    lost = Counter()
    for l in range(1, q + 1):
        a = comb(q, l) * (u - 1) ** (q - l)
        for f in range(2):
            x = int(
                re.search(
                    r"\| %d, %s => (0x[0-9a-f]+)" % (l, "true" if f else "false"), z
                )[1],
                16,
            )
            for k in range(l + 1):
                d = x % B
                x //= B
                v = ceil_div(a * d * D, u**q * A)
                if f <= l - k and v >= t and a >= e:
                    w[k, l - k, 0, 0, f, 0, 0] = v
                else:
                    lost[k] += a * d
            assert not x
    return w, Counter({k: ceil_div(z * D, u**q * A) for k, z in lost.items()})


def advance(u, q, r, t, w, old, *, observe=None):
    a, b = [
        (u - 1, u),
        (u - 1, u),
        (2 * u - 2, 2 * u - 1),
        (32 * u - 32, 32 * u - 31),
        (1, 1),
        (1, 1),
    ][r]
    i0, b0 = (u, 1) if r == 0 else (16, 7)
    # Evaluate foldAge separately at 1 before unpacking its 1024-bit fields.
    v = Counter()
    masses = Counter()
    for (k, i, g, c, f, m, h), z in w.items():
        free = q - k - i - g - c
        masses[k, i, g, f, m] += z * a**c * 5**h * 3 ** (c - h) * (a + b) ** free
        v[k, i, g, f, m] += (
            z * a**c * (1 + 4 * L) ** h * (1 + 2 * L) ** (c - h) * (a + b * L) ** free
        )
    # Scatter the inputs of feed. Of the g second-age entries select h
    # marked and z ordinary ones. The g-h-z survivors age one more step.
    rows = Counter()
    for (k, i, g, f, m), packed in v.items():
        assert masses[k, i, g, f, m] < L
        p = q - k - i - g
        aa = a**p
        total = 0
        for age in range(p + 1):
            x = packed % L
            total += x
            packed //= L
            if x:
                for h in range(m + 1):
                    for z in range(g - m + 1):
                        l = k + age + h + z
                        if l > 9:
                            continue
                        n = l - k
                        rows[l, i, g - h - z, f, m - h, n, h + z] += (
                            ceil_div(x, aa) * 4**h * comb(g - m, z) * 2**z
                        )
        assert total == masses[k, i, g, f, m] and packed == 0
    # Widen the 1024-bit packets into independent integer fields.
    due = Counter()
    tests = Counter()
    for (l, i, g, f, m, n, t0), z in rows.items():
        c = dense(i0, b0, q, l, n, t0)
        tests[l, i, g, f, m] += sum(c.values()) * z
        for (k, h), z0 in c.items():
            if z0:
                due[k, l - k, i, g, h, f, m] += z * z0
    assert all(v + A <= L for v in tests.values())
    kept = Counter()
    lost = Counter()
    for key, v in due.items():
        y = ceil_div(v, A)
        if key[1] < key[4] or y < t:
            lost[key[0]] += y
        else:
            kept[key] = y
    if observe is not None:
        observe(masses, tests, due, lost)
    lost.update(transfer(q, i0, b0, w, old))
    return kept, lost


def transfer(q, i0, b0, w, old):
    """Project the previous carry and round the overflow price separately."""
    lost = Counter()
    # Spill an upper price for all populations above the retained cap.
    gross = Counter()
    if q > 9:
        for (k, i, g, c, f, m, h), z in w.items():
            assert i >= f
            gross[k] += z
    for j in range(q + 1):
        p0 = spill = 0
        for l in range(q + 1):
            if old[l] == 0 and gross[l] == 0:
                continue
            for h in range(min(q - l, 2) + 1):
                for z in range(max(q - l - 2, 0) + 1):
                    if j > l + h + z or h + z >= 26:
                        continue
                    n = h + z
                    share = (
                        comb(min(q - l, 2), h)
                        * 4**h
                        * comb(max(q - l - 2, 0), z)
                        * 2**z
                    )
                    price = max(
                        sum(dense(i0, b0, q, l + n, n, k)[j, r] for r in range(2))
                        for k in range(n + 1)
                    )
                    p0 += old[l] * share * price
                    if l + n > 9:
                        spill += gross[l] * share * price
        lost[j] += ceil_div(p0, A) + ceil_div(spill, A)
    return lost


def settings(u, q):
    assert 3 <= q <= 28
    if q >= 20:
        # At these loads flightUpper permits an arbitrary choice of thresholds.
        return tuple(ceil(10000 * v / weight(u, q)) for v in (u**q, D))
    if q <= 5:
        name = "LightSmallUse3to5"
    elif q <= 7:
        name = "LightSmallUse6to7"
    elif q == 8:
        name = "ReplayQ8"
    elif q <= 15:
        name = "ReplayQ9To15"
    else:
        name = f"ReplayQ{q}"
    row = read(J + name).split(f"def settings{q} ")[1].split("theorem")[0]
    pairs = re.findall(r"\(([0-9]+),([0-9]+)\)", row)
    assert len(pairs) == 3
    return tuple(map(int, pairs[WIDTHS.index(u)]))


def streams(u, q=6):
    e, t = settings(u, q)
    if q == 6:
        assert (e, t) == setup(u)
    w, old = boot(u, q, e, t)
    for r in range(7):
        if r:
            w, old = advance(u, q, r - 1, t, w, old)
        p = Counter({s: w[s] + old[s[0]] for s in marks(q) if w[s] + old[s[0]]})
        assert w.keys() <= set(marks(q))
        if r < 6:
            assert max(p.values(), default=0) < D
        if r == 6 and q == 6:
            v = [sum(f for s, f in p.items() if s[0] == k) for k in range(q + 1)]
            assert v == first_totals(u)
        yield p
