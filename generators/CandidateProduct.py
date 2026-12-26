"""Exact conditional Product recurrence, CandidateProductEquations §§2–4."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from pathlib import Path
import re

from .CandidateProductRows import SHAPES

GROWTH = F(111, 100)
REFUND = F(40, 39)
SCALE = 1 << 244
LANES = 49


def unit_cap(a):
    z = 2**18 * 4992 * 2160
    acc = F(z * 2**52 * 255**15 * (2**62 // 255**6) * 5713, 2**256)
    return acc * 2**127 * a / (29 * 2826571050756)


def ends(offset, bits):
    a, b = divmod(bits, 2)
    m = (2*1537*offset + a) % 2049
    return m, (m+1-2*a) % 2049, (2*m+b) % 2049, (2*m+1-b) % 2049


def convolve(left, right):
    out = Counter()
    for a, x in left.items():
        for b, y in right.items():
            out[a | b] += x*y
    return out


def covered(mask):
    return mask & 3 == 3 and (mask & 4 or mask & 24 == 24)


@cache
def guard_laws():
    """OR-convolve masks per target; transpose to labelled bits for the three tails."""
    path = Path(__file__).resolve().parents[1] / "src/Alias29ContactsRanks.lean"
    line, = re.findall(r"weights12 : List Nat := \[([0-9, ]+)\]", path.read_text())
    weights = list(map(int, line.split(",")))
    if len(weights) != 165 or sum(weights) != 255:
        raise ValueError("expected 165 guard weights of total mass 255")
    words = []
    for index, weight in enumerate(weights):
        i, j = divmod(index + (index >= 153), 14)
        if weight:
            words.append((i, j, 22-i-j, weight))
    targets = [(*ends(0, t)[1:], *word) for t in range(4) for word in words]
    masks = [(Counter(), Counter()) for _ in targets]
    vectors = (Counter(), Counter())
    for offset in range(-3, 4):
        side = int(offset != 0)
        for t in range(4):
            m, x, v, z = ends(offset, t)
            for i, j, h, freq in words:
                bits = [0]*5
                for row, (opp, leaf, sib, a, b, c, count) in enumerate(targets):
                    flags = (v == sib or (z == sib and b <= j),
                             (v == leaf and c <= h) or (z == leaf and j == 13 and c == 0),
                             m == opp or (x == opp and a <= i),
                             2*opp in (v, z), 2*opp+1 in (v, z))
                    mask = 0
                    for bit, flag in enumerate(flags):
                        bits[bit] <<= count
                        if flag:
                            bits[bit] += (1 << count)-1
                            mask |= 1 << bit
                    masks[row][side][mask] += freq
                vectors[side][tuple(bits)] += freq

    hits = Counter()
    for target, (center, side) in zip(targets, masks):
        row = {0: 1}
        for k in range(4):
            col = row
            for t in range(4):
                hits[k, t] += target[-1] * sum(n for mask, n in col.items() if covered(mask))
                col = convolve(col, side)
            row = convolve(row, center)
    means = {(k, t): F(n, 1020**(k+1)*6120**t) for (k, t), n in hits.items()}

    def count_hits(a, b, c, d, e):
        return (a & b & (c | (d & e))).bit_count()

    tails = {(1, 0): Counter(), (2, 0): Counter(), (1, 1): Counter()}
    for v, freq in vectors[0].items():
        tails[1, 0][count_hits(*v)] += freq
        for side, helpers in enumerate(vectors):
            for w, times in helpers.items():
                hits = count_hits(*(a | b for a, b in zip(v, w)))
                tails[2-side, side][hits] += freq*times
    for key, hist in tails.items():
        if F(sum(x*n for x, n in hist.items()), 1020*hist.total()) != means[key]:
            raise ValueError(f"guard first moment mismatch at {key}")
    return means, tails


@cache
def arrivals(h, w, free, quiet):
    """Unnormalised side-count distribution, with bucket 4 absorbing the tail."""
    den = 2048 * (39 if quiet else 1)
    row = [1, 0, 0, 0, 0]
    for rate in [48]*h + [12]*w + [6]*free:
        p = rate * (40 if quiet else 1)
        row = ([(den-p)*v + (p*row[i-1] if i else 0) for i, v in enumerate(row[:4])]
               + [den*row[4] + p*row[3]])
    return row


@cache
def guard_inputs(q, k):
    means, tails = guard_laws()
    unit = unit_cap(745)
    base = F(2**59+131, 131*2**52) / unit * 16 * 2**44 * k / (q * 2**16)

    def clip(t, theta):
        mean = means.get((k, t), 1)
        if not theta:
            return mean
        if theta >= 1:
            return 0
        if (k, t) not in tails:
            return mean * (1-theta)
        hist = tails[k, t]
        a, b = theta.as_integer_ratio()
        return F(sum(n*max(0, b*x-1020*a) for x, n in hist.items()), 1020*b*hist.total())

    return [[ceil(SCALE*clip(t, base*2**r if r else 0)) for t in range(5)] for r in range(LANES)]


@cache
def guard(q, k, n, h, w):
    dist = arrivals(h, w, n-w, True)
    den = 2**204 * (2048*39)**(n+h)
    return tuple(-(-sum(a*b for a, b in zip(dist, lane)) // den) for lane in guard_inputs(q, k))


def block(j, u):
    if j == 0:
        return 0, F(0)
    if j <= 2:
        return ({16: 1, 32: 2}[u] if j == 1 else 4), F(u, u-1)
    if j <= 4:
        factor = 2 if j == 3 else 32
        return 4, F(factor*(u-1)+1, factor*(u-1))
    return (4 if j <= 7 else 5), F(1)


def polynomial(r, a, b, n, c, d):
    """Coefficients of (a+bX)^r (c+dX)^n."""
    out = [1]
    for left, right in [(a, b)]*r + [(c, d)]*n:
        out = [left*x + right*y for x, y in zip(out+[0], [0]+out)]
    return out


def scalar(q, u, survivors):
    """R and radii as integers in units 2^-244. Maximise separately for each i."""
    means, _ = guard_laws()
    base = [SCALE]*(q+1)
    for k in range(4):
        n = q-k
        base[k] = max(ceil(SCALE * sum(v*means.get((k, t), 1)
                                      for t, v in enumerate(arrivals(r, 0, n-r, False)))
                           / GROWTH**r / 2048**n) for r in range(n+1))
    values, radius = {11: base}, {}

    @cache
    def envelope(shape, alpha, k):
        # A common denominator lets us compare the coefficients before rounding.
        size = SHAPES[shape][1]
        n = q-k
        den = size * (16*size)**k * (32768*size)**n * 100**(2*q)
        rows = []
        for m in range(n+1 if shape else 1):
            rows.append([v * (32768*size)**(n-m) * 111**(2*(k+m-i)) * 100**(2*(n-m+i))
                         for i, v in enumerate(survivors[shape, k, m])])
        a, b = alpha.as_integer_ratio()
        best = [0]*(q+1)
        for r in range(n+1):
            coeff = polynomial(r, 100*b, 400*b, n-r, 111*b, 111*a)
            trial = [0]*(q+1)
            for weight, row in zip(coeff, rows):
                if weight:
                    for i, entry in enumerate(row):
                        trial[i] += weight * entry
            best = list(map(max, best, trial))
        return den, rows, best, den*(111*b)**n

    for j in reversed(range(11)):
        shape, alpha = block(j, u)
        values[j] = []
        for k in range(q+1):
            den, rows, best, divisor = envelope(shape, alpha, k)
            def dot(row, divisor):
                return -(-sum(x*y for x, y in zip(row, values[j+1])) // divisor)
            for m, row in enumerate(rows):
                radius[j, k, m] = dot(row, den)
            values[j].append(dot(best, divisor))
    envelope.cache_clear()
    return values, radius


@cache
def quota(q, u, seen):
    """Block 3: split each capped payment between adjacent powers of two."""
    cap = q//2
    pay = F(1)
    weights = [F(0)]*4
    for a in range(4):
        last = pay
        remaining = q-2-2*a
        pay = (last*comb(remaining, 2)*REFUND/(16*(u-1)*(a+1))
               if a < 3 and remaining >= 2 else F(0))
        pairs = cap if a == 3 else min(cap, max(1, seen//2) + a)
        chi = F(16*q, q+30*pairs)
        mass = min(1, last) - min(1, pay)
        for i in range(3):
            if chi <= 2**(i+1):
                fraction = chi/2**i-1
                weights[i] += mass*(1-fraction)
                weights[i+1] += mass*fraction
                break
    if min(weights) < 0 or sum(weights) != 1:
        raise ValueError(f"invalid quota at {q}, {u}, {seen}")
    return weights


@cache
def selection(n, w, alpha):
    return polynomial(w, 1, 2, n-w, 1, alpha)


def offers(q, u, j, k, x, y, h, w, radius):
    """Return first-discard payment and individual rounded selection factors."""
    n = q-k-x-y-h
    _, alpha = block(j, u)
    drop = F(0)
    terms = []
    for t, z in enumerate(selection(n, w, alpha)):
        if not z:
            continue
        for l in range(h+1):
            m, rem = t+l, h-l
            if k+m > 8 or m > 4 or q-n+t > 9:
                drop += z * comb(h, l) * 4**l * GROWTH**rem * radius[j, k, m]
                continue
            if (t, l) == (1, 0):
                raw = [(0, (n-w)*alpha*REFUND), (1, w*alpha*REFUND)]
            else:
                factor = z * comb(h, l) * REFUND**m
                raw = [(2 if l == 1 else 0, factor * (4**l if l >= 2 else 1))]
            maximum = min(q, 9) - k - x - y - m
            if 3 <= j <= 9 and 0 < rem < maximum:
                chord = [(0, F(maximum-rem, maximum)), (maximum, F(rem, maximum))]
            else:
                chord = [(rem, 1)]
            mix = quota(q, u, min(q, q-n+w+t)) if j == 3 else (1,)
            for role, weight in raw:
                if weight:
                    for older, share in chord:
                        for shift, part in enumerate(mix):
                            if part:
                                terms.append((m, role, older, shift, ceil(2**20*weight*share*part)))
    precision = 40 + 12*(10-j) + 80
    payment = ceil(drop * REFUND**n * GROWTH**(2*(x+y)) / 2**(244-precision))
    return payment, terms


@cache
def lane_indices(shift):
    # Mean stays in lane zero even for a positive shift.
    return [0] + [min(LANES-1, max(0, r+shift)) for r in range(1, LANES)]


def index_edges(rows):
    edges = defaultdict(list)
    for (shape, role, k, m, a, b), weights in rows.items():
        shifts = [(lane_indices(i-5), w) for i, w in enumerate(weights) if i and w]
        edges[shape, role, k, m].append((a, b, weights[0], shifts))
    return edges


def cell(q, u, survivors, rows):
    """Start from the roots. Memoise only states reached by retained edges."""
    values, radius = scalar(q, u, survivors)
    edges = index_edges(rows)

    @cache
    def contract(j, k, x, y, m, role, older):
        shape, _ = block(j, u)
        out = [0]*LANES
        for a, b, flat, shifts in edges[shape, role, k, m]:
            lane = visit(j+1, k+m-a-b, y+b, a, x, older)
            if flat:
                add = flat*lane[0]
                out = [v+add for v in out]
            for indices, weight in shifts:
                out = [v+weight*lane[i] for v, i in zip(out, indices)]
        return out

    @cache
    def visit(j, k, x, y, h, w):
        if j == 11:
            return guard(q, k, q-k-x-y-h, h, w)
        payment, terms = offers(q, u, j, k, x, y, h, w, radius)
        result = [payment]*LANES
        for m, role, older, shift, weight in terms:
            lane = contract(j, k, x, y, m, role, older)
            result = [v+weight*lane[i] for v, i in zip(result, lane_indices(shift))]
        return tuple(-(-v >> 68) for v in result)

    mean = excess = F(0)
    for k in range(1, q+1):
        prob = F(comb(q, k)*(u-1)**(q-k), u**q)
        if k > 8:
            mean += prob * values[0][k] / SCALE
            excess += prob * values[0][k] / SCALE
        else:
            lane = visit(0, k, 0, 0, 0, 0)
            factor = prob / (REFUND**(q-k) * 2**172)
            mean += factor * lane[0]
            excess += factor * (lane[16] if u == 16 else F(15*lane[16]+67*lane[17], 82))
    guard.cache_clear()
    visit.cache_clear()
    contract.cache_clear()
    return excess, mean
