"""Price the later sibling antichains and compute date-dependent rates."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod

import Uniform2754WorkerThreeEarlyRates as F
from Uniform2754WorkerThreeEarlyArcs import allowances
from Uniform2754WorkerThreeEarlySieve import B, ceildiv

U = 32
UNIT = B * U
COST = 1 << 88
ALPHA = 1 << 25
WEIGHT = 1 << 80
SHAPE = (1, 2, 4, 8, 17, 42, 76, 250)
W = F.weights()
TYPES = tuple(sorted(W))
ZERO = (0,) * 10
assert TYPES == tuple(1 << j for j in range(8))


def ceilq(x):
    return ceildiv(x.numerator, x.denominator)


def available(w, r):
    assert w <= r
    if w == r or w == 1:
        return W[w]
    return W[w] - (r // w - 1)


@cache
def onto(J, d):
    # Weight of the length-d words using each site at least once.
    return sum(
        (-1) ** (len(J) - a.bit_count())
        * sum(w for i, w in enumerate(J) if a >> i & 1) ** d
        for a in range(1 << len(J))
    )


@cache
def small(d):
    if not d:
        return (((), 1),)
    return tuple(
        (J, onto(J, d))
        for k in range(1, d + 1)
        for J in combinations_with_replacement(TYPES[:6], k)
        if all(n <= W[w] for w, n in Counter(J).items())
    )


@cache
def possible(J, top):
    r = top or max(J, default=1)
    return prod(comb(available(w, r), n) for w, n in Counter(J).items())


@cache
def choose(q, c, top, limit):
    def score(d):
        return Q(
            sum(
                v * possible(J, top) * (q + 15) ** len(J) * B ** (d - len(J))
                for J, v in small(d)
            ),
            (B * c) ** d,
        )

    return min(range(limit + 1), key=score)


@cache
def polynomial(q, c):
    terms = {}

    def split(K, left, w):
        if left <= 0 or len(K) == 4:
            terms[K] = WEIGHT
        elif w < 64:
            d = choose(q, left, max(K, default=0), 4 - len(K))
            for J, a in small(d):
                terms[J + K] = min(WEIGHT, ceildiv(a * WEIGHT, left**d))
        else:
            for n in range(1 + min(W[w], 4 - len(K))):
                split((w,) * n + K, left - n * w, w // 2)
                if n * w >= left:
                    break

    split((), c, 128)
    return terms


@cache
def parts(K):
    count = Counter(K)
    answer = []
    for take in product(*(range(v + 1) for v in count.values())):
        J = tuple(w for w, h in zip(count, take, strict=True) for _ in range(h))
        n = prod(
            comb(available(w, K[-1]) - h, v - h)
            for (w, v), h in zip(count.items(), take, strict=True)
        )
        answer.append((J, n))
    return answer


@lru_cache(maxsize=32)
def expansion(q, c):
    # Each row of the transform fixes particular sites of classes J.
    terms = polynomial(q, c)
    K = list(terms)
    entries = defaultdict(list)
    for i, k in enumerate(K):
        factor = terms[k] * UNIT ** (4 - len(k))
        for j, n in parts(k):
            entries[j].append((i, factor * n))
    row = entries.pop(())
    code = tuple(tuple(w.bit_length() - 1 for w in k) for k in K)
    transforms = [(tuple(w.bit_length() - 1 for w in j), v) for j, v in entries.items()]
    return code, row, transforms


def root(n, k):
    lo, hi = 0, 1 << ceildiv(n.bit_length(), k)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**k >= n:
            hi = mid
        else:
            lo = mid
    return hi


@lru_cache(maxsize=32768)
def price(q, c, Y):
    # H and all the fixed-J numerators have the same denominator.
    # Increase the eight proposed weights by a common factor until
    # every order of selection fits. D and O are separate singletons.
    code, row, transforms = expansion(q, c)
    charges = Y[2:]
    products = [prod(charges[a] for a in k) for k in code]
    h = sum(products[i] * v for i, v in row) + (Y[0] + Y[1]) * WEIGHT * UNIT**3
    shape = tuple(a * b for a, b in zip(SHAPE, charges, strict=True))
    largest = [0] * 5
    for j, terms in transforms:
        v = sum(products[i] * d for i, d in terms)
        g = prod(shape[t] for t in j)
        largest[len(j)] = max(largest[len(j)], ceildiv(v, g))
    # A common scale on a fine grid avoids a large jump when the
    # proposal is rounded up. Both grid divisions go up.
    scale = 1 << 20
    f = max(root(ceildiv(largest[k] * (ALPHA * scale) ** k, h), k) for k in range(1, 5))
    cap = tuple(ceildiv(u * ALPHA * UNIT**3 * WEIGHT, h) for u in Y[:2])
    A = cap + tuple(ceildiv(a * f, scale) for a in shape)
    return A, ceildiv(h * COST, WEIGHT * UNIT**4)


@cache
def forms(guard, n):
    initial, layers = F.graph(guard)
    if n == 9:
        return tuple(v for pair in initial for v in pair)
    return layers[n - 10][1]


@lru_cache(maxsize=131072)
def linear(guard, n, A):
    if A == ZERO:
        return (0,) * len(forms(guard, n))
    return tuple(F.dot(A[2:], x) for x in forms(guard, n))


@lru_cache(maxsize=65536)
def transport(guard, rows):
    # rows[n-9] is the vector of the root at date s-n.
    # Combine the short lags on a common suffix, then take
    # a separate maximum per remaining lag.
    early = 0
    values = [0]
    if guard:
        g = linear(True, 9, rows[0])
        values = [max(a, b) for a, b in zip(g[::2], g[1::2], strict=True)]
        early += 3 * rows[0][0] + 7 * rows[0][1]
    early += rows[1][0] + 3 * rows[1][1] + rows[2][1]
    for n, _, edges in F.graph(guard)[1]:
        gross = linear(guard, n, rows[n - 9])
        if n <= 13:
            values = [values[i] + gross[j] for i, j in edges]
        else:
            early += max(gross)
    return early + max(values)


def used(A, s, j, flag):
    block = s // 4

    def at(t):
        if not 0 <= t < len(A):
            return ZERO
        d = block - t // 4
        if t > j and 1 <= d <= 3 and not (flag >> (d - 1) & 1):
            return ZERO
        return A[t]

    return tuple(at(s - n) for n in range(9, 20))


@cache
def basic(u, q):
    return tuple(F.basic(u, q, s) for s in range(46))


@cache
def complete(height, r):
    assert 0 < r < UNIT
    p = Q(r, UNIT)
    if height == 1:
        return ceilq(COST * p)
    v = Q(0)
    for _ in range(height):
        v = p * p + 2 * p * v + v * v / p
    return ceilq(COST * v)


def dated(u, q, e, j, triple, *, wave_window=False):
    c = F.coverage(q, wave_window=wave_window)
    assert min(c) > 0
    D = allowances(triple)
    P = []
    A = []
    H = []
    # Only the second and third preceding blocks can contribute
    # to an arrival. For a guard only the third is relevant.
    arrivals = [[] for _ in range(4)]
    for s, b in enumerate(basic(u, q)):
        base = b + (e if s >= 11 else 0) + (F.initial_extra(u) if 11 <= s <= 14 else 0)
        if 10 <= s - j <= 19:
            base += D[s - j]

        def amount(flag, guard):
            if not b:
                return 0
            x = transport(guard, used(A, s, j, flag))
            return ceilq((base + Q(x, ALPHA) + (2 * e if guard else 0)) * U)

        p = amount(7, False)
        P.append(p)
        if s < 44:
            for i, M in enumerate(arrivals):
                M.append(p if i == 3 or s < j + 11 else amount(2 * i + 1, False))
        if 9 <= s <= 44:
            t = s - 9
            assert len(A) == t
            if t == j:
                a, h = ZERO, COST
            elif t < j:
                both = bool(P[t])
                h = ceildiv(max(P[t : t + 2]) * (1 + both) * COST, UNIT)
                a = (
                    (ALPHA // 2, ALPHA // 2) if both else (0, ALPHA if h else 0)
                ) + ZERO[2:]
            else:
                Y = [P[t], P[t + 1], P[s]]
                Y.extend(max(P[s - i], P[s + 1 - i]) for i in range(1, 8))
                a, h = price(q, c[t], tuple(max(U, v) for v in Y))
            A.append(a)
            H.append(h)
        if s == 44:
            guard = tuple(ceildiv(amount(flag, True), U) for flag in (3, 7))
    assert 0 < max(P) < UNIT and 0 < max(guard) < B
    assert all(x <= p for M in arrivals for x, p in zip(M, P[:44], strict=True))
    for t in range(36, 44):
        h = complete(44 - t, max(P[t + 2 :]))
        H.append(ceildiv((P[t] + P[t + 1]) * COST, UNIT) + h)
    r = ceildiv(max(P[j + 1 : j + (3 if triple else 10)]), U)
    return r, tuple(map(tuple, arrivals)), guard, tuple(H), tuple(P), tuple(A)
