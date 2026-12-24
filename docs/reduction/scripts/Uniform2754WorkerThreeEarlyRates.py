"""Selection weights and transport of marked positions to later slots."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, prod

from Uniform2754WorkerThreeEarlyWave import coverage

S = 1 << 112
SINGLES = 5


def up(x):
    return -(-x.numerator // x.denominator)


BASE = 2048
SHIFT = 1 << 23
SMALL = (1, 2, 4, 8, 16, 32, 64)


@cache
def weights():
    return Counter(
        1 << (7 - i) if x in (0, 1 << i) else 1 << (8 - i)
        for i in range(8)
        for x in range(1 + (1 << i))
    )


def term(m, r, w, k):
    return sum(
        comb(k, d) * r * w**d * BASE ** (d - 1) * m[k - d] for d in range(1, k + 1)
    )


@cache
def moments(r):
    # Entry k equals BASE^k times the kth moment under the product functional.
    m = [1, 0, 0, 0, 0]
    for w, N in weights().items():
        if w == 128:
            continue
        for _ in range(N):
            for k in (4, 3, 2, 1):
                m[k] += term(m, r, w, k)
    return tuple(m)


def chosen(r, J, degree=4):
    # Remove the designated sites and then keep just terms employing all of them.
    m = list(moments(r))
    for w in J:
        for k in (1, 2, 3, 4):
            m[k] -= term(m, r, w, k)
    for w in J:
        m = [term(m, r, w, k) for k in range(5)]
    return m[degree]


def ceildiv(x, y):
    return -(-x // y)


def upper_root(x, y, d):
    assert x > 0 and y > 0 and d > 0
    l = 0
    h = 1
    while h**d * y < x:
        h *= 2
    while h - l > 1:
        m = (h + l) // 2
        if m**d * y >= x:
            h = m
        else:
            l = m
    return h


def cumulant_check(r, J, degree=4):
    # Independent moment formula for the remaining Bernoulli sum.
    assert 1 <= degree <= 4
    k = len(J)

    def powers(h):
        return sum(n * w**h for w, n in weights().items() if w < 128) - sum(
            w**h for w in J
        )

    a = r * powers(1)
    b = r * (BASE - r) * powers(2)
    c = r * (BASE - r) * (BASE - 2 * r) * powers(3)
    d = r * (BASE - r) * (BASE**2 - 6 * r * (BASE - r)) * powers(4)
    num = 0
    for s in range(1 << k):
        x = a + BASE * sum(w for j, w in enumerate(J) if s >> j & 1)
        value = (
            x,
            x**2 + b,
            x**3 + 3 * x * b + c,
            x**4 + 6 * x * x * b + 3 * b * b + 4 * x * c + d,
        )
        num += (-1) ** (k - s.bit_count()) * value[degree - 1]
    assert (num * r**k) % BASE**k == 0
    return (num * r**k) // BASE**k


def small_sets(degree=4):
    L = weights()
    for d in range(1, degree + 1):
        for J in combinations_with_replacement(SMALL, d):
            if all(k <= L[w] for w, k in Counter(J).items()):
                yield J


def fanout(A, n):
    # Residue prices relative to the oriented outer subtree start.
    J = [0] * 2049
    for d in range(1, 11):
        i = n - 2 - d
        if not 0 <= i <= 7:
            continue
        L = 1 << i
        jump = 1 << d
        for x in range(L + 1):
            w = (128 if x in (0, L) else 256) // L
            rate = ((BASE >> d) - 1) * A[w]
            h = x * jump - jump // 2
            for z in range(h, h + jump):
                J[z % 2049] += rate
    return J


def roll(values, new, n, low):
    m = len(values)
    # b extends the previous suffix by one older bit.
    out = []
    for b in range(2 * m):
        left = (low + 512 * b - ((3 << (n - 2)) if b < m else 0)) % 2049
        row = values[b % m]
        out.append(
            [
                x + y
                for x, y in zip(row, (new + new)[left : left + len(row)], strict=True)
            ]
        )
    return out


def inverse_fanout(A, n):
    # For each destination invert the interval of possible last turns.
    out = [0] * 2049
    for z in range(2049):
        for d in range(1, 11):
            i = n - d - 2
            if not 0 <= i <= 7:
                continue
            base = 1 << i
            jump = 1 << d
            # y is the unreduced start of the donor's successor interval,
            # translated by half its width. Endpoints carry half weight.
            y = (z + jump // 2) % 2049
            while y < (base + 1) * jump:
                x = y // jump
                w = (128 if x in (0, base) else 256) // base
                out[z] += ((BASE >> d) - 1) * A[w]
                y += 2049
    return out


WEIGHTS = SMALL + (128,)
NONE = (0,) * len(WEIGHTS)


@cache
def ratios(r, degree):
    # For each order k take the largest selected numerator divided by
    # the product of the k single-site numerators. This removes c from
    # the expensive part of the selection check.
    assert 0 < r < BASE and 2 <= degree <= 4
    assert weights()[128] == 3 and set(weights()) == set(WEIGHTS)
    assert moments(r)[degree] == cumulant_check(r, (), degree)
    one = {w: chosen(r, (w,), degree) for w in SMALL}
    maxima = [Q(0)] * (degree + 1)
    count = 0
    for J in small_sets(degree):
        k = len(J)
        v = chosen(r, J, degree)
        assert v > 0 and v == cumulant_check(r, J, degree)
        maxima[k] = max(maxima[k], Q(v, prod(one[w] for w in J)))
        count += 1
    assert count == {2: 35, 3: 118, 4: 321}[degree]
    return tuple(one[w] for w in SMALL), tuple(maxima[1:])


@cache
def selection(r, degree, c):
    if c == 0:
        # Sweep §2 permits dropping the request and all its contacts.
        return NONE, Q(1)
    assert 0 < c <= 256 and SINGLES == 5
    one, maxima = ratios(r, degree)
    moment = moments(r)[degree]
    single = r * BASE ** (degree - 1) * c**degree
    total = SINGLES * single + moment
    if total >= (BASE * c) ** degree:
        # Use the constant 1 instead, without any outgoing sites.
        return NONE, Q(1)
    h = 0
    for k, ratio in enumerate(maxima, 1):
        a = ratio.numerator * (SHIFT * moment) ** k
        b = ratio.denominator * total
        if h**k * b < a:
            h = upper_root(a, b, k)
        assert h**k * b >= a
    A = tuple(ceildiv(h * v, moment) for v in one) + (ceildiv(SHIFT * single, total),)
    assert all(x * moment >= h * v for x, v in zip(A[:-1], one, strict=True))
    assert A[-1] * total >= SHIFT * single
    return A, Q(total, (BASE * c) ** degree)


@cache
def columns(n):
    # Each residue carries a linear form in the eight selection weights.
    # Check all columns by the forward and inverse interval rules.
    forms = []
    for w in WEIGHTS:
        unit = {v: int(v == w) for v in WEIGHTS}
        values = fanout(unit, n)
        assert values == inverse_fanout(unit, n)
        forms.append(values)
    return tuple(zip(*forms, strict=True))


@cache
def graph(guard):
    # Merge identical lists of linear forms, retaining the two guard
    # alternatives separately. An edge appends one lag to a shorter list.
    low = 512 if guard else 1024
    radix = 2049
    if guard:
        f = columns(9)
        pairs = [(f[z], f[(z - 384) % 2049]) for z in range(low, 2049)]
        codes = {pair: i for i, pair in enumerate(sorted(set(pairs)))}
        initial = tuple(codes)
        rows = [[codes[pair] * radix for pair in pairs]]
    else:
        initial = ()
        rows = [[0] * 513]
    layers = []
    for n in range(10, 20):
        f = columns(n)
        ids = {x: i for i, x in enumerate(sorted(set(f)))}
        assert len(ids) <= radix
        joined = roll(rows, [ids[x] for x in f], n, low)
        states = {}
        rows = [
            [states.setdefault(x, len(states) * radix) for x in row] for row in joined
        ]
        layers.append((n, tuple(ids), tuple(divmod(x, radix) for x in states)))
    return initial, tuple(layers)


def dot(a, v):
    return sum(x * y for x, y in zip(a, v, strict=True))


def transfer(choices, s, guard=False):
    initial, layers = graph(guard)
    if guard:
        A = choices[s - 9]
        values = [max(dot(A, x), dot(A, y)) for x, y in initial]
    else:
        values = [0]
    for n, forms, edges in layers:
        if n > s:
            break
        A = choices[s - n]
        new = [dot(A, f) for f in forms]
        values = [values[i] + new[j] for i, j in edges]
    return max(values)


def direct(choices, s, guard):
    # Full position and suffix rectangle, without merging or a basis.
    def terms(n):
        return fanout(dict(zip(WEIGHTS, choices[s - n], strict=True)), n)

    if guard:
        f = terms(9)
        rows = [[max(f[z], f[(z - 384) % 2049]) for z in range(512, 2049)]]
    else:
        rows = [[0] * 513]
    for n in range(10, min(s, 19) + 1):
        rows = roll(rows, terms(n), n, 512 if guard else 1024)
    return max(map(max, rows))


def basic(u, q, s):
    n = 2**s
    if u * n <= 1024:
        return Q(0)
    hits = (u * n + 2048) // 2049 - n // 2049
    return max(Q(q), Q(q * BASE * hits, (u - 1) * n))


def initial_extra(u):
    return 2 if u == 16 else 0


@cache
def complete_price(height, r):
    # At most one repeated boundary marker below a split.
    p = Q(r, BASE)
    v = Q(0)
    for _ in range(height):
        v = p * p + 2 * p * v + v * v / p
    return v


def forward(u, q, e, *, compare=False, wave_window=False):
    c = coverage(q, wave_window=wave_window)
    assert min(c) >= (0 if wave_window else 1)
    degree = 4 if q <= 51 else 3 if q <= 60 else 2
    P, choices, H = [], [], []
    for s in range(46):
        b = basic(u, q, s)
        if not b:
            P.append(0)
        else:
            x = transfer(choices, s)
            if compare:
                assert x == direct(choices, s, False)
            if s >= 10:
                x += 4 * choices[s - 10][-1]
            if s >= 11:
                x += choices[s - 11][-1]
            exits = (e if s >= 11 else 0) + (initial_extra(u) if 11 <= s <= 14 else 0)
            P.append(up(b + exits + Q(x, SHIFT)))
        if 9 <= s <= 44:
            t = s - 9
            assert len(choices) == t
            a, value = selection(max(P[t:]), degree, c[t])
            choices.append(a)
            H.append(value)

    x = transfer(choices, 44, True)
    if compare:
        assert x == direct(choices, 44, True)
    x += 10 * choices[35][-1] + 4 * choices[34][-1] + choices[33][-1]
    g = up(basic(u, q, 44) + 3 * e + Q(x, SHIFT))
    assert 0 < max(P) < BASE and 0 < g < BASE
    for t in range(36, 44):
        r = max(P[t + 2 :])
        tail = Q(r, BASE) if t == 43 else complete_price(44 - t, r)
        H.append(Q(P[t] + P[t + 1], BASE) + tail)
    return tuple(P), max(P), g, tuple(up(S * h) for h in H)


@cache
def prices(u, q, e, *, wave_window=False):
    return forward(u, q, e, wave_window=wave_window)


def check_transfers(*, wave_window=False):
    # Use one actual row of each degree, varying width and exit bracket.
    for u, q, e in ((32, 46, 1), (64, 59, 8), (16, 68, 29)):
        assert forward(u, q, e, compare=True, wave_window=wave_window) == prices(
            u, q, e, wave_window=wave_window
        )
