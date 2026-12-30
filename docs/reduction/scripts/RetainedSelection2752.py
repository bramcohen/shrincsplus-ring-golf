"""Exact check of Retained.Recorded.Selection e j b s (src/Uniform2752RetainedSelection.lean)
for the nine endpoints e, j < 36 with supported 1 j b, and j < s < 36: 10134 rows.

The Lean definitions are transliterated (Wave.coverage, polynomial, Later.charge,
askY, donor, dated, Raw.fee), and every table is parsed from the Lean sources in
src/. Nothing is imported from other scripts. Arithmetic is exact (integers and
Fraction). See docs/reduction/RetainedSelectionCheck2752.md.

Run from the checkout root: python3 -I -B docs/reduction/scripts/RetainedSelection2752.py
"""
import re, sys
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

def src(m):
    return Path('src', m + '.lean').read_text()


def num(t):
    t = t.strip()
    return int(t, 16) if t.startswith('0x') else int(t)


def parse_chain(text, name):
    """def NAME (j : Nat) (b : Bool) : T := if j = J then (if b then X else Y) else ... ; returns f(j,b)."""
    i = text.index(f'def {name} ')
    body = text[i:].split(':=', 1)[1]
    end = re.search(r'\n(def |theorem |-- End|end |\n)', body)
    body = body[:end.start()] if end else body
    table = {}
    for m in re.finditer(r'if j = (\d+) then (\(if b then (\S+) else (\S+?)\)|(\S+)) else', body):
        j = int(m.group(1))
        table[j] = (m.group(3), m.group(4)) if m.group(3) else (m.group(5), m.group(5))
    tail = re.split(r'\belse\s*\n', body)[-1].strip()
    m = re.fullmatch(r'\(if b then (\S+) else (\S+?)\)', tail)
    default = (m.group(1), m.group(2)) if m else (tail, tail)
    def f(j, b):
        x = table.get(j, default)
        return x[0] if b else x[1]
    return f, table, default

ENDS = (1, 2, 3, 4, 5, 8, 13, 20, 33)

# dated
dsrc = src('Uniform2752RetainedDated')
DROW = {e: parse_chain(dsrc, f'datedRow{e}')[0] for e in ENDS}
def dated(e, j, b, s):
    return (num(DROW[e](j, b)) >> (16 * s)) % 65536

# donor
osrc = src('Uniform2752RetainedDonor')
OROW = {e: parse_chain(osrc, f'donorRow{e}')[0] for e in ENDS}
def donor(e, j, b, s, i):
    return (num(OROW[e](j, b)) >> (26 * (10 * s + i))) % 2**26

# price: (rates e j b).tariff.price s = Raw.fee = read prices 89 s
asrc = src('Uniform2752RetainedArithmetic')
RAW = {}
for m in re.finditer(r'^def (a\d+_\d+_[01]) : Raw := ⟨(0x[0-9a-f]+|\d+), (0x[0-9a-f]+|\d+),', asrc, re.M):
    RAW[m.group(1)] = int(m.group(3), 0)
RCH = {e: parse_chain(asrc, f'rates{e}')[0] for e in ENDS}
def fee_num(e, j, b, s):
    return (RAW[RCH[e](j, b)] >> (s * 89)) & (2**89 - 1)

# wave coverage: Wave.coverage 29 cap29 Q29.u Q29.d
wsrc = src('Alias29WaveNumbers')
CAP29 = int(re.search(r'def cap29 : ℕ := (\d+)', wsrc).group(1))
bsrc = src('Uniform2752LargeFirstBook29')
QU = int(re.search(r'def u : ℕ := (0x[0-9a-f]+)', bsrc).group(1), 16)
QD = int(re.search(r'def d : ℕ := (0x[0-9a-f]+)', bsrc).group(1), 16)

def bound(z, n): return (z // 65536**n) % 4096
def reach(z, t): return bound(z, max(0, 46 - t))
def bookCaps(q, z, u, d, s):
    if s == 46: return q
    if s == 45: return min(reach(z, 45), reach(u, 45))
    return min(min(reach(z, s), reach(u, s)), reach(d, s + 1))
def windowK(q, K, n, w):
    if n == 0: return min(w, K(46))
    return min(w, min(K(max(0, 46 - n)), (q + windowK(q, K, n - 1, 2 * w)) // 2 if w <= 1024 else w))
def required(q, z, u, d, t):
    K = lambda s: bookCaps(q, z, u, d, s)
    return max(0, max(0, 256 - windowK(q, K, max(0, 36 - t), 256)) - (2 if t == 35 else 0))
COVERAGE = [required(29, CAP29, QU, QD, t) for t in range(36)]

# TK
tsrc = src('Uniform2752InteriorBandTariffCheck')
m = re.search(r'def TK : Uniform2752InteriorBandTariff.Consts := ⟨(\d+), (\d+), (\d+), (\d+), \[([\d, ]+)\], \[([\d, ]+)\]⟩', tsrc)
TK = dict(weight=int(m.group(1)), unit=int(m.group(2)), b=int(m.group(3)), common=int(m.group(4)))

# Uniform2752InteriorBandTariff
WTAB = dict([(1, 2), (2, 129), (4, 65), (8, 33), (16, 17), (32, 9), (64, 5), (128, 3)])
def W(w): return WTAB.get(w, 0)
def available(w, r): return W(w) if (w == r or w == 1) else max(0, W(w) - max(0, r // w - 1))
def binom(n, k):
    acc = 1
    for i in range(k): acc = acc * max(0, n - i) // (i + 1)
    return acc
def runs(xs):
    if not xs: return []
    x, rest = xs[0], runs(xs[1:])
    if rest:
        (y, n), tl = rest[0], rest[1:]
        return [(y, n + 1)] + tl if x == y else [(x, 1), (y, n)] + tl
    return [(x, 1)]
def cwrAux(f, ts, k):
    if f == 0: return []
    if k == 0: return [[]]
    if not ts: return []
    t, rest = ts[0], ts[1:]
    return [[t] + c for c in cwrAux(f - 1, ts, k - 1)] + cwrAux(f - 1, rest, k)
def cwr(ts, k): return cwrAux(len(ts) + k + 1, ts, k)
def onto(J, d):
    s = 0
    for a in range(2 ** len(J)):
        sub = sum(x for p, x in enumerate(J) if (a >> p) & 1)
        pc = sum(1 for p in range(len(J)) if (a >> p) & 1)
        sign = 1 if (len(J) - pc) % 2 == 0 else -1
        s += sign * sub ** d
    return s
@lru_cache(None)
def small(d):
    if d == 0: return [([], 1)]
    out = []
    for k in range(d):
        for J in cwr([1, 2, 4, 8, 16, 32], k + 1):
            if all(n <= W(w) for w, n in runs(J)):
                out.append((J, max(0, onto(J, d))))
    return out
def possible(J, top):
    r = max(1, max(J, default=0)) if top == 0 else top
    p = 1
    for w, n in runs(J): p *= binom(available(w, r), n)
    return p
def choose(q, c, top, limit):
    def numf(d):
        return sum(v * possible(J, top) * (q + 15) ** len(J) * TK['b'] ** max(0, d - len(J)) for J, v in small(d))
    best = (0, numf(0), 1)
    for i in range(limit):
        d = i + 1
        n = numf(d); den = (TK['b'] * c) ** d
        if n * best[2] < best[1] * den: best = (d, n, den)
    return best[0]
def merge(le, f, xs, ys):
    out = []
    while True:
        if f == 0: return out + xs + ys
        if not xs: return out + ys
        if not ys: return out + xs
        if le(xs[0], ys[0]): out.append(xs[0]); xs = xs[1:]
        else: out.append(ys[0]); ys = ys[1:]
        f -= 1
def halve(xs):
    if len(xs) >= 2:
        p = halve(xs[2:]); return [xs[0]] + p[0], [xs[1]] + p[1]
    return xs, []
def msort(le, f, xs):
    if f == 0: return xs
    if len(xs) <= 1: return list(xs)
    a, b = halve(xs)
    return merge(le, len(xs), msort(le, f - 1, a), msort(le, f - 1, b))
def keyOf(j): return sum(5 ** c for c in j)
def code(w): return w.bit_length() - 1
def resolve(T):
    srt = msort(lambda x, y: keyOf([code(w) for w in x[0]]) <= keyOf([code(w) for w in y[0]]), 20, T)
    acc, last = [], None
    for kv in reversed(srt):
        key = keyOf([code(w) for w in kv[0]])
        if last is not None and last == key: acc = [kv] + acc[1:]
        else: acc = [kv] + acc
        last = key
    return acc
def cdiv(n, d): return (n + d - 1) // d
def leaf(q, T, Ks, left):
    d = choose(q, left, max(Ks, default=0), max(0, 4 - len(Ks)))
    for J, a in small(d):
        T = [(J + Ks, min(TK['weight'], cdiv(a * TK['weight'], left ** d)))] + T
    return T
def split(q, f, T, Ks, left, w):
    if f == 0: return T
    if left == 0 or len(Ks) == 4: return [(Ks, TK['weight'])] + T
    if w < 64: return leaf(q, T, Ks, left)
    acc, done = T, False
    for n in range(1 + min(W(w), 4 - len(Ks))):
        if done: continue
        acc, done = split(q, f - 1, acc, [w] * n + Ks, max(0, left - n * w), w // 2), left <= n * w
    return acc
@lru_cache(None)
def polynomial(q, c):
    return tuple((tuple(J), v) for J, v in resolve(split(q, 3, [], [], c, 128)))

# Later
def vector(J): return tuple(list(J).count(2 ** i) for i in range(8))
def peak(K): return max([i for i in range(8) if K[i] > 0], default=0)
def capacity(r, i): return available(2 ** i, 2 ** r)
def ways(r, K, j):
    p = 1
    for i in range(8): p *= comb(max(0, capacity(r, i) - j[i]), max(0, K[i] - j[i]))
    return p
@lru_cache(None)
def termKeys(s):
    T = polynomial(29, COVERAGE[s] if s < 36 else 0)
    keys = {}
    for J, v in T:
        b = vector(J); keys[b] = max(keys.get(b, 0), v)
    return keys
@lru_cache(None)
def waysc(K, k): return ways(peak(K), K, k)

def askY(e, j, b, s, i):
    return max(32, max(dated(e, j, b, s + 9 - i), 0 if i == 0 else dated(e, j, b, s + 10 - i)))

COUNTS = [k for k in product(range(5), repeat=8) if 1 <= sum(k) <= 4]
assert len(COUNTS) == 494

def colint(s, Y, k):
    """column * 2^80 * 2^64, exact (|K| <= 4 for every key)."""
    tot = 0
    for K, n in termKeys(s).items():
        if all(k[i] <= K[i] for i in range(8)):
            sk = sum(K); assert sk <= 4
            u = 1
            for i in range(8): u *= Y[i] ** K[i]
            tot += waysc(K, k) * n * u * 2 ** (16 * (4 - sk))
    return tot
SC = 2 ** 144

def check(e, j, b, s):
    Y = [askY(e, j, b, s, i) for i in range(8)]
    A = [donor(e, j, b, s, i) for i in range(10)]
    d0, d1 = dated(e, j, b, s), dated(e, j, b, s + 1)
    fn = fee_num(e, j, b, s)
    res = {}
    # total: spot0 + spot1 + column 0 <= fee   (scale 2^144)
    res['total'] = F(fn * 2 ** 56 - (d0 + d1) * 2 ** 128 - colint(s, Y, (0,) * 8), SC)
    res['direct'] = F(fn * A[0], 2 ** 113) - F(d0, 65536)
    res['other'] = F(fn * A[1], 2 ** 113) - F(d1, 65536)
    worst = None; ratio = None
    for k in COUNTS:
        L = colint(s, Y, k)
        sk = sum(k)
        u = 1
        for i in range(8): u *= A[2 + i] ** k[i]
        # fee * prod alpha^k - L / 2^144 = (fn*u*2^144 - L*2^(88+25 sk)) / 2^(232+25 sk)
        num_ = fn * u * SC - L * 2 ** (88 + 25 * sk)
        if num_ < 0 or worst is None or num_ * worst[3] < worst[0] * 2 ** (232 + 25 * sk):
            cand = (num_, k, L, 2 ** (232 + 25 * sk))
            if worst is None or F(cand[0], cand[3]) < F(worst[0], worst[3]): worst = cand
        if L > 0:
            r = F(fn * u * SC, L * 2 ** (88 + 25 * sk))
            if ratio is None or r < ratio[0]: ratio = (r, k)
    res['marked'] = F(worst[0], worst[3])
    return res, worst, ratio

def ratios(e, j, b, s):
    """rhs/lhs for total, direct, other and the least over the 494 marked counts."""
    Y = [askY(e, j, b, s, i) for i in range(8)]
    A = [donor(e, j, b, s, i) for i in range(10)]
    d0, d1 = dated(e, j, b, s), dated(e, j, b, s + 1)
    fn = fee_num(e, j, b, s)
    out = {'total': F(fn * 2 ** 56, (d0 + d1) * 2 ** 128 + colint(s, Y, (0,) * 8)),
           'direct': F(fn * A[0] * 2 ** 16, d0 * 2 ** 113) if d0 else None,
           'other': F(fn * A[1] * 2 ** 16, d1 * 2 ** 113) if d1 else None}
    m = None
    for k in COUNTS:
        L = colint(s, Y, k)
        if L == 0: continue
        u = 1
        for i in range(8): u *= A[2 + i] ** k[i]
        r = F(fn * u * SC, L * 2 ** (88 + 25 * sum(k)))
        if m is None or r < m: m = r
    out['marked'] = m
    return out


if __name__ == '__main__':
    assert len(RAW) == 612
    assert set(COVERAGE) == {206, 207, 208, 209, 211, 214, 217, 220, 224, 225, 227}
    rows, fails, best = 0, 0, {}
    for e in ENDS:
        for j in range(36):
            for b in (False, True):
                if b and j < 4: continue
                for s in range(j + 1, 36):
                    rows += 1
                    r = ratios(e, j, b, s)
                    for name, v in r.items():
                        if v is None: continue
                        if v < 1: fails += 1
                        if name not in best or v < best[name][0]: best[name] = (v, (e, j, b, s))
    for name in ('total', 'direct', 'other', 'marked'):
        v, at = best[name]
        print(name, 'least rhs/lhs - 1', f'{float(v - 1):.4e}', 'at e j b s', *at)
    print('selection rows', rows, 'fails', fails)
    print('least excess', ' '.join(f'{n} {float(best[n][0] - 1):.4e}' for n in ('total', 'direct', 'other', 'marked')))
