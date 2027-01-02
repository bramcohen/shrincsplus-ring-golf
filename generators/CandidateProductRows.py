"""Independent integer counts for CandidateProductEquations §§2.3 and 3.1."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import accumulate, product
from pathlib import Path
import re

SHAPES = (("top", 255, 4), ("second", 255, 3), ("second", 255, 2),
          ("second", 255, 1), ("middle", 1445, 0), ("last", 2025, 0))
RATES = ((1, 1, 1, 1), (2, 1, 1, 1), (4, 2, 1, 1),
         (0, 4, 2, 1), (0, 0, 4, 2), (0, 0, 0, 4))

# Evaluate the bin polynomial at U. Only unpack after signed differences
# have cancelled. The sum of the absolute contributions is bounded by
# 2^15 corners, 16 signed hats per corner (<2^22 each), eight masks and
# at most eight factors of norm <2^21 (15 windows and 8 visit/send terms).
BIN_BITS = 224
U = 1 << BIN_BITS


def corners(shape):
    name, size, _ = SHAPES[shape]
    source = (Path(__file__).resolve().parents[1] / "src/Alias29Alphabet.lean").read_text()
    bank, = re.findall(rf"def {name} : Nat := 0x([0-9a-fA-F]+)", source)
    value = int(bank, 16)
    words = [tuple((value >> (16*i + 4*d)) & 15 for d in range(4)) for i in range(size)]
    end = tuple(max(col) + 1 for col in zip(*words))
    # One bit per labelled word, including repeats. Each day admits a prefix
    # of digit values; intersect day sets to count any half-open window.
    below = [[sum(1 << i for i, w in enumerate(words) if w[d] < x)
              for x in range(limit+1)] for d, limit in enumerate(end)]
    signs = [(eps, (-1)**sum(eps)) for eps in product(range(2), repeat=4)]
    signed = Counter()
    hats = [sum(max(0, min(4096*n - (2048*size >> b), (4096*size >> b) - 2048*n))
                * U**b for b in range(12)) for n in range(size+1)]
    for y in product(*(range(n) for n in end)):
        a, b, c, d = y
        mass = (below[0][a+1] & below[1][b+1] & below[2][c+1] & below[3][d+1]).bit_count()
        if mass:
            for eps, sign in signs:
                signed[tuple(v + e for v, e in zip(y, eps))] += sign * hats[mass]
    for x, coeff in signed.items():
        if coeff:
            counts = {}
            for lo in range(5):
                bits = (1 << size) - 1
                counts[lo, lo] = size
                for d in range(lo, 4):
                    bits &= below[d][x[d]]
                    counts[lo, d+1] = bits.bit_count()
            yield coeff, tuple(v == limit for v, limit in zip(x, end)), counts


def profile(start, full, counts, mask, rates):
    z = [0]*13
    for (lo, hi), count in counts.items():
        if 0 < lo <= start or (hi < 4 and not full[hi]):
            continue
        if mask & ((1 << (hi+1)) - (1 << lo)):
            continue
        column = (3 if lo else 0) + (2 if hi == 4 else int(hi == 0))
        scale = 1 << (lo if hi == 4 else 3+lo-hi)
        term = (scale >> bool(lo)) * count
        z[column] += term
        if lo:
            z[column+3] += term * rates[lo-1]
    for i in range(start, 4):
        for offset, rate in ((0, 1), (3, rates[i])):
            send = 8 * counts[i, i+1] * rate
            z[3+offset+(i == 0)] += 8 * counts[i, i] * full[i] * rate
            z[3+offset+(i < 2)] += send
            z[(11 if offset else 9)+(i < 2)] += send
    return tuple(z)


def survivors(profiles, shape):
    """Multiply the two linear survivor factors, combining equal factors first."""
    factors = Counter()
    for z, coeff in profiles.items():
        # Signed coefficients at U=1, recovered modulo U-1.
        weight = (coeff + U//2) % (U-1) - U//2
        if weight % 2048:
            raise ValueError("nonintegral corner weight")
        factors[z[0]+z[1], z[2], z[3]+z[4], z[5]] += weight // 2048
    result = {(k, m): [0]*(k+m+1) for k in range(29)
              for m in range(29-k if shape else 1)}
    for (a, b, c, d), weight in factors.items():
        if not weight:
            continue
        center = [weight]
        for k in range(29):
            poly = center
            for m in range(29-k if shape else 1):
                row = result[k, m]
                for i, v in enumerate(poly):
                    row[i] += v
                poly = [c*x + d*y for x, y in zip(poly+[0], [0]+poly)]
            center = [a*x + b*y for x, y in zip(center+[0], [0]+center)]
    return result


def multiply(poly, terms):
    out = defaultdict(int)
    for da, db, factor, send in terms:
        if factor or send:
            for (a, b), v in poly.items():
                out[a+da, b+db] += v*factor + (v*send << BIN_BITS)
    return out


def counts_by_exit(profiles, marked, masked):
    """Propagate a bin polynomial for each pair of exponents of X and Y."""
    result = defaultdict(int)
    for z, coeff in profiles.items():
        if not coeff:
            continue
        center = [(1, 0, z[0], 0), (0, 1, z[1], 0), (0, 0, z[2], 0)]
        free = [(1, 0, z[3]-z[9], z[9]), (0, 1, z[4]-z[10], z[10]), (0, 0, z[5], 0)]
        entrants = {(0, 0): coeff}
        if marked:
            entrants = multiply(entrants, [(1, 0, z[6]-z[11], z[11]),
                                           (0, 1, z[7]-z[12], z[12]), (0, 0, z[8], 0)])
        for m in range(int(marked), 5):
            poly = entrants
            for k in range(9-m):
                if not masked or (k and m):
                    for (a, b), v in poly.items():
                        if not masked or a+b < k+m:
                            result[k, m, a, b] += v
                if k < 8-m:
                    poly = multiply(poly, center)
            if m < 4:
                entrants = multiply(entrants, free)
    return result


def prefixes(shape, role, points, unmarked):
    start = SHAPES[shape][2]
    total = shifted = None
    for mask in range(0, 16 if shape else 1, 2):
        if role == mask == 0:
            profiles = unmarked
        else:
            profiles = Counter()
            for coeff, full, windows in points:
                profiles[profile(start, full, windows, mask, RATES[role])] += coeff
        parts = counts_by_exit(profiles, role != 0, mask != 0)
        if not mask:
            total = parts
            shifted = parts.copy()
        else:
            sign = (-1)**mask.bit_count()
            for key, value in parts.items():
                shifted[key] += sign*value
    for key, value in total.items():
        k, m, a, b = key
        all_bins = value % (U-1)
        packed = shifted[key] if k and a+b < k+m else 0
        bins = []
        for _ in range(16):
            packed, digit = divmod(packed, U)
            bins.append(digit)
        flat = all_bins - sum(bins)
        if packed or flat < 0 or all_bins % 2048:
            raise ValueError(f"invalid exit coefficients: {shape}, {role}, {key}")
        if all_bins:
            yield key, list(accumulate([flat, *bins]))


def rounded(shape, key, prefix):
    k, m, a, b = key
    size = SHAPES[shape][1]
    den = 2048 * size * (16*size)**k * (32768*size)**m
    i = k + m - a - b
    # Integer numerator weights, with a common denominator for the secant.
    split, scale = [(0, 1)], 1
    if shape == 0 and i == 1:
        split = [(-4, 1)]
    elif shape == 0 and i >= 3:
        s = -1 if i <= 4 else -2
        power = 2**(1-s)
        split, scale = [(s, 2*i-power), (s+1, power-i)], i
    slots = [prefix[0]*scale] + [0]*20
    for beta, (left, right) in enumerate(zip(prefix, prefix[1:])):
        if left != right:
            for shift, weight in split:
                slots[5+beta-m+shift] += weight*(right-left)
    prior = 0
    row = []
    for value in accumulate(slots):
        top = -(-(value << 60) // (den*scale))
        row.append(top-prior)
        prior = top
    return row


def tables(shape):
    points = list(corners(shape))
    unmarked = Counter()
    for coeff, full, windows in points:
        unmarked[profile(SHAPES[shape][2], full, windows, 0, RATES[0])] += coeff
    scalar = survivors(unmarked, shape)
    folded = {}
    for role in range(1 if shape < 4 else 6):
        for key, prefix in prefixes(shape, role, points, unmarked):
            index = (min(role, 2), *key)
            folded[index] = list(map(max, folded[index], prefix)) if index in folded else prefix
    return scalar, {key: rounded(shape, key[1:], v) for key, v in folded.items()}


def serialized(rows):
    """Lexicographic ASCII records, including the last LF (§5)."""
    return b"".join((" ".join(map(str, (*key, *values))) + "\n").encode("ascii")
                    for key, values in sorted(rows.items()))


def generate():
    survivors, edges = {}, {}
    for shape in range(len(SHAPES)):
        scalar, rank = tables(shape)
        survivors.update({(shape, *key): row for key, row in scalar.items()})
        edges.update({(shape, *key): row for key, row in rank.items()})
    for name, rows, size, expected in (
            ("survivor", survivors, 2204, "84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0"),
            ("rank", edges, 5863, "8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056")):
        digest = sha256(serialized(rows)).hexdigest()
        if len(rows) != size or digest != expected:
            raise ValueError(f"{name}: got {len(rows)} rows, SHA-256 {digest}")
    return survivors, edges
