"""Generate and check the candidate Product ALL cells using integer arithmetic.

Run with Python 3.11+, a C++17 compiler and GMP. All inputs are read from
src/Alias29Alphabet.lean, Alias29ContactsRanks.lean and Alias29Pooled.lean.
Standard output has rows q u E M0. Progress goes to standard error.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
import hashlib
from itertools import accumulate, pairwise, product
from math import lcm
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeOrdinary as ordinary

SRC = ordinary.SRC
BITS = 244
SCALE = 1 << BITS
RANK_BITS = 60
SURVIVOR_SHA256 = "84227267bb6b98f5e797cc4e96b24f8b17296cd3182a81201e7c391e1e3692c0"
ROWS_SHA256 = "ffe0632c9bf0878d8c70b06d6cd3ebf63a4da60663328cc9018717fa775ee57f"
FOLDED_SHA256 = "8a02db9e80e6369b09743f708e951e518612ceeb1beda49cbaaa9c862b553056"
ALL_SHA256 = "fb057777c12b708e2b1bbe7c3529bba6b3be395e5f7d978111fdfd56bf202b16"

RATES = (
    (1, 1, 1, 1),
    (2, 1, 1, 1),
    (4, 2, 1, 1),
    (0, 4, 2, 1),
    (0, 0, 4, 2),
    (0, 0, 0, 4),
)
ALPHABETS = (
    ("top", 255, 4),
    ("second", 255, 3),
    ("second", 255, 2),
    ("second", 255, 1),
    ("middle", 1445, 0),
    ("last", 2025, 0),
)


@cache
def signed_bounds(name, size):
    """Four finite differences of each interpolated cumulative rank count."""
    text = (SRC / "Alias29Alphabet.lean").read_text()
    bank = int(re.search(rf"def {name} : Nat := 0x([0-9a-fA-F]+)", text)[1], 16)
    assert 0 < bank < 1 << (16 * size)
    words = [tuple((bank >> (16 * i + 4 * d)) & 15 for d in range(4)) for i in range(size)]
    caps = tuple(max(col) for col in zip(*words))
    cuts = [[sum(1 << i for i, w in enumerate(words) if w[d] < t) for t in range(cap + 2)]
            for d, cap in enumerate(caps)]
    # At corner x multiply the four backward differences. A missing
    # neighbor contributes zero, including just beyond the last rank.
    weights = defaultdict(Counter)
    for x in product(*(range(cap + 1) for cap in caps)):
        included = (1 << size) - 1
        for d in range(4):
            included &= cuts[d][x[d] + 1]
        mass = included.bit_count()
        if mass:
            for step in product((0, 1), repeat=4):
                corner = tuple(a + b for a, b in zip(x, step, strict=True))
                weights[corner][mass] += (-1)**sum(step)

    @cache
    def bins(mass):
        return [max(0, min(4096 * mass - ((2048 * size) >> i),
                           ((4096 * size) >> i) - 2048 * mass)) for i in range(12)]

    rows = []
    for x, diffs in sorted(weights.items()):
        coeff = [0] * 12
        for mass, sign in diffs.items():
            if sign:
                for i, b in enumerate(bins(mass)):
                    coeff[i] += b * sign
        if not any(coeff):
            continue
        windows = {}
        for lo in range(5):
            active = (1 << size) - 1
            for hi in range(lo, 5):
                windows[lo, hi] = active.bit_count()
                if hi < 4:
                    active &= cuts[hi][x[hi]]
        full = tuple(a == b + 1 for a, b in zip(x, caps, strict=True))
        rows.append((windows, full, coeff))
    return rows


def profiles(shape, role, mask):
    name, size, start = ALPHABETS[shape]
    rates = RATES[role]
    for windows, full, bins in signed_bounds(name, size):
        # Three exits each for initial, ordinary and marked owners.
        # The four trailing columns count sends within those totals.
        z = [0] * 13
        for (lo, hi), mass in windows.items():
            if lo and lo <= start:
                continue
            if any(mask & (1 << d) for d in range(lo, hi + 1)):
                continue
            if hi < 4 and not full[hi]:
                continue
            col = (3 if lo else 0) + (2 if hi == 4 else int(hi == 0))
            mult = (1 << lo if hi == 4 else (8 << lo) >> hi) // (2 if lo else 1)
            z[col] += mult * mass
            if lo:
                z[col + 3] += mult * mass * rates[lo - 1]
        for i in range(start, 4):
            visit = 8 * size * full[i]
            send = 8 * windows[i, i + 1]
            for col, scol, rate in ((3, 9, 1), (6, 11, rates[i])):
                z[col + int(i == 0)] += visit * rate
                z[col + int(i < 2)] += send * rate
                z[scol + int(i < 2)] += send * rate
        assert min(z) >= 0 and max(z) < 2**31
        yield z, bins


def generate_rows(work, exe):
    path = work / "rows"
    with path.open("x") as out, subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=out,
                                                   text=True) as proc:
        with proc.stdin as stream:
            for s, (name, size, _) in enumerate(ALPHABETS):
                for role in range(1 if s < 4 else 6):
                    for mask in range(0, 16, 2):
                        print(8 * s + role, size, mask, len(signed_bounds(name, size)), file=stream)
                        for z, bins in profiles(s, role, mask):
                            print(*z, *bins, file=stream)
        if proc.wait():
            raise RuntimeError("Product row calculation failed")
    assert hashlib.sha256(path.read_bytes()).hexdigest() == ROWS_SHA256
    print("rank rows", ROWS_SHA256, file=sys.stderr, flush=True)
    return path


def guard_inputs():
    """Compute Guard by unions of actual contributions for each target column."""
    text = (SRC / "Alias29ContactsRanks.lean").read_text()
    weights = list(
        map(
            int,
            re.search(r"weights12 : List Nat := \[([0-9, ]+)\]", text)[1].split(","),
        )
    )
    assert len(weights) == 165 and sum(weights) == 255
    words = []
    for i, mu in enumerate(weights):
        a, b = divmod(i + (i >= 153), 14)
        if mu:
            words.append((a, b, 22 - a - b, mu))

    def ends(offset, bits):
        x = (offset * pow(4, -1, 2049)) % 2049
        b, c = divmod(bits, 2)
        mid = (2 * x + b) % 2049
        return (
            mid,
            (2 * x + 1 - b) % 2049,
            (2 * mid + c) % 2049,
            (2 * mid + 1 - c) % 2049,
        )

    def add(law, step):
        out = Counter()
        for flags, p in law.items():
            for new, value in step.items():
                out[flags | new] += p * value
        return out

    pairs = [
        (not offset, ends(offset, bits)) for offset in range(-3, 4) for bits in range(4)
    ]
    # In parallel count, for each helper, the target columns it serves.
    # Each bit represents one of 1020 labelled targets. This keeps both
    # helpers of a pair on the same target when computing a histogram.
    masks = [[0] * 5 for _ in range(len(pairs) * len(words))]
    position = 0
    total = Counter()
    for target in range(4):
        _, opp, leaf, sib = ends(0, target)
        for a, b, c, mult in words:
            active, side = Counter(), Counter()
            bits = ((1 << mult) - 1) << position
            position += mult
            row = 0
            for center, (m, x, v, z) in pairs:
                law = active if center else side
                extra = (8 if 2 * opp in (v, z) else 0) + (
                    16 if 2 * opp + 1 in (v, z) else 0
                )
                for i, j, h, count in words:
                    flag = extra
                    if v == sib or (z == sib and b <= j):
                        flag += 1
                    if (v == leaf and c <= h) or (z == leaf and j == 13 and c == 0):
                        flag += 2
                    if m == opp or (x == opp and a <= i):
                        flag += 4
                    law[flag] += count
                    for d in range(5):
                        if flag >> d & 1:
                            masks[row][d] |= bits
                    row += 1
            assert sum(active.values()) == 1020 and sum(side.values()) == 6120
            central = {0: 1}
            for k in range(4):
                prob = central
                for r in range(4):
                    total[k, r] += mult * sum(
                        x
                        for f, x in prob.items()
                        if f & 3 == 3 and (f & 4 or f & 24 == 24)
                    )
                    prob = add(prob, side)
                central = add(central, active)
    out = {(k, r): Q(v, 1020 ** (k + 1) * 6120**r) for (k, r), v in total.items()}
    for (k, r), v in out.items():
        assert 0 <= v <= min(out.get((k + 1, r), 1), out.get((k, r + 1), 1))
    assert position == 1020

    def serve(p, q):
        s, t, r, x, y = (a | b for a, b in zip(p, q, strict=True))
        return (s & t & (r | (x & y))).bit_count()

    center, other = [], []
    for ((central, _), word), mask in zip(product(pairs, words), masks, strict=True):
        (center if central else other).append((tuple(mask), word[-1]))
    support = {}
    for key, partners in (((1, 0), [((0,) * 5, 1)]), ((2, 0), center), ((1, 1), other)):
        counts = [0] * 1021
        for p, a in center:
            for q, b in partners:
                counts[serve(p, q)] += a * b
        k, r = key
        den = 1020**k * 6120**r
        assert sum(counts) == den
        tail = moment = 0
        points = [(0, 0)]
        for i in range(1020, -1, -1):
            tail += counts[i]
            moment += counts[i] * i
            points.append((moment, tail))
        assert Q(moment, den * 1020) == out[key]
        support[key] = den, points[::-1]
    return out, support


def prefix(i):
    if i == 1:
        return {-4: Q(1)}
    if i <= 2:
        return {0: Q(1)}
    shift = -1 if i <= 4 else -2
    ratio = Q(2 << (-shift), i)
    return {shift: 2 - ratio, shift + 1: ratio - 1}


def read_rows(rows, path):
    """Combine the four H profiles by prefix sums and keep the unmarked totals."""
    counts = defaultdict(list)
    totals = defaultdict(Counter)
    for line in rows.read_text().splitlines():
        h, k, t, l, a, b, n, flat, *v = map(int, line.split())
        j, r = divmod(h, 8)
        m = t + l
        assert n * 2048 == sum(v) + flat and len(v) == 16
        assert min([flat, *v]) >= 0
        if not r:
            totals[j, k, m][k + m - a - b] += n
        if m <= 4:
            counts[j, min(r, 2), k, m, a, b].append(list(accumulate([flat, *v])))
    with path.open("x") as out:
        for (j, r, k, m, a, b), roles in sorted(counts.items()):
            assert len(roles) <= (4 if r == 2 else 1)
            radix = ALPHABETS[j][1]
            den = 2048 * radix * (16 * radix) ** k * (32768 * radix) ** m
            c = [max(u) for u in zip(*roles, strict=True)]
            start = prefix(k + m - a - b) if j == 0 else {0: Q(1)}
            # Flat first, then all shifts from -4 through 15.
            v = [Q(c[0])] + [Q() for _ in range(20)]
            for d, (p, q) in enumerate(pairwise(c)):
                for e, w in start.items():
                    if w and q > p:
                        assert -4 <= d - m + e <= 15
                        v[5 + d - m + e] += w * (q - p)
            assert sum(v) == c[-1]
            z = [-((-s * (1 << RANK_BITS)) // den) for s in accumulate(v)]
            w = [z[0], *(y - x for x, y in pairwise(z))]
            assert min(w) >= 0 and sum(w) == z[-1]
            if z[-1]:
                print(j, r, k, m, a, b, *w, file=out)
    return totals


@cache
def powers(n, a, b):
    """Coefficients of the scalar selection polynomial, one row per recent count."""
    out = []
    for r in range(n + 1):
        p = [1]
        for j in range(n):
            low, high = (100 * b, 400 * b) if j < r else (111 * b, 111 * a)
            p = [x * low + y * high for x, y in zip(p + [0], [0] + p, strict=True)]
        out.append(p)
    return out, (111 * b) ** n


def survivor_groups(s):
    """Signed weights of the four unmarked counts after removing the bins."""
    groups = Counter()
    for v, bins in profiles(s, 0, 0):
        w = sum(bins)
        if not w:
            continue
        assert w % 2048 == 0
        a, b, c, d, e, f = map(int, v[:6])
        groups[a + b, c, d + e, f] += int(w // 2048)
    return {key: w for key, w in groups.items() if w}


def exact_totals(s, limit):
    """Evaluate every coefficient of the signed survivor polynomial exactly."""
    totals = {
        (k, m): [0] * (k + m + 1)
        for k in range(limit + 1)
        for m in range(limit - k + 1 if s else 1)
    }
    for (a, b, c, d), w in survivor_groups(s).items():
        centers = [w]
        for k in range(limit + 1):
            p = centers
            for m in range(limit - k + 1 if s else 1):
                z = totals[k, m]
                for i, x in enumerate(p):
                    z[i] += x
                if s and k + m < limit:
                    p = [x * c + y * d for x, y in zip(p + [0], [0] + p, strict=True)]
            centers = [
                x * a + y * b for x, y in zip(centers + [0], [0] + centers, strict=True)
            ]
    return totals


def complete_totals(totals):
    """Match the detailed rows through eight and extend them through 28."""
    digest = hashlib.sha256()
    checked = 0
    for s, (_, size, _) in enumerate(ALPHABETS):
        for (k, m), v in exact_totals(s, 28).items():
            assert len(v) == k + m + 1 and min(v) >= 0
            assert sum(v) <= size * (16 * size) ** k * (24 * min(4, s) * size) ** m
            if k + m <= 8:
                assert v == [totals[s, k, m][i] for i in range(len(v))]
                checked += 1
            totals[s, k, m] = v
            digest.update((" ".join(map(str, (s, k, m, *v))) + "\n").encode())
    assert checked == 234 and len(totals) == 2204
    assert digest.hexdigest() == SURVIVOR_SHA256
    print(
        "survivor rows",
        len(totals),
        "matched",
        checked,
        "SHA256",
        digest.hexdigest(),
        file=sys.stderr, flush=True,
    )
    return totals


class Bank:
    """Fixed scalar matrices for histories leaving the retained counts."""

    def __init__(self, totals, means):
        self.totals = complete_totals(totals)
        self.means = means

    @cache
    def row(self, s, k, m):
        if not s and m:
            return (), 1
        r = ALPHABETS[s][1]
        den = r * (16 * r) ** k * (32768 * r) ** m
        z = self.totals[s, k, m]
        assert len(z) == k + m + 1
        return [
            (i, v * 12321 ** (k + m - i) * 10000**i) for i, v in enumerate(z) if v
        ], den * 10000 ** (k + m)

    def price(self, s, k, m, next_layer):
        row, den = self.row(s, k, m)
        return ceil_div(sum(x * next_layer[i] for i, x in row), den)

    @cache
    def matrix(self, s, k, n, a, b):
        pol, den = powers(n, a, b)
        rows = [self.row(s, k, m) for m in range(n + 1)]
        lcd = lcm(*(q for _, q in rows))
        columns = [[] for _ in range(k + n + 1)]
        for m, (v, d) in enumerate(rows):
            for i, c in v:
                columns[i].append((m, c * (lcd // d)))
        # The maximizer may vary with the destination i, independently of prices.
        out = [max(sum(x * p[m] for m, x in row) for p in pol) for row in columns]
        return out, lcd * den

    @cache
    def terminal(self, k, n):
        if k >= 4:
            return SCALE
        den = lcm(*(self.means[k, i].denominator for i in range(4)))
        v = [int(den * self.means[k, i]) for i in range(4)] + [den]
        best = 0
        for j in range(n + 1):
            z = v
            for i in range(n):
                a = 48 if i < j else 6
                z = [
                    (2048 - a) * x + a * y
                    for x, y in zip(z, z[1:] + z[-1:], strict=True)
                ]
            best = max(
                best, ceil_div(z[0] * SCALE * 100**j, den * 2048**n * 111**j)
            )
        return best

    @cache
    def value(self, q, u, b, k):
        if b == 11:
            return self.terminal(k, q - k)
        r, den = self.matrix(shape(u.bit_length() - 5, b), k, q - k, *rate(u, b).as_integer_ratio())
        return ceil_div(
            sum(x * self.value(q, u, b + 1, i) for i, x in enumerate(r)), den
        )


def shape(t, j):
    return 0 if not j else t + 1 if j == 1 else 4 if j < 8 else 5


def rate(u, j):
    if not j:
        return Q(0)
    if j <= 2:
        return Q(u, u - 1)
    if j == 3:
        return Q(2 * u - 1, 2 * u - 2)
    if j == 4:
        return Q(32 * u - 31, 32 * u - 32)
    return Q(1)


def ceil_div(n, d):
    assert n >= 0 and d > 0
    return (n + d - 1) // d


def guard_price(k, r, threshold, means, support):
    if threshold >= 1:
        return Q(0)
    mean = means.get((k, r), Q(1))
    if not threshold:
        return mean
    if (k, r) in support:
        den, points = support[k, r]
        moment, tail = points[(1020 * threshold) // 1 + 1]
        return (Q(moment, 1020) - threshold * tail) / den
    return mean * (1 - threshold)


def make_input(q, u, cutoff, path, bank, support):
    # The scalar fallback is common to the mean and all 48 positive lanes.
    with path.open("x") as f:
        print(q, u, BITS, file=f)
        print(*(bank.value(q, u, 0, k) for k in range(q + 1)), file=f)
        for b in range(11):
            print(*rate(u, b).as_integer_ratio(), file=f)
            nxt = [bank.value(q, u, b + 1, k) for k in range(q + 1)]
            for k in range(min(q, 8) + 1):
                s = shape(u.bit_length() - 5, b)
                print(*(bank.price(s, k, m, nxt) for m in range(q - k + 1)), file=f)
        for k in range(min(q, 8) + 1):
            for r in range(5):
                prices = []
                for lane in range(66):
                    threshold = cutoff * u * 2**44 * Q(k, q) * Q(2**lane, 2**16) if lane else Q(0)
                    value = guard_price(k, r, threshold, bank.means, support)
                    prices.append(ceil_div(value.numerator * SCALE, value.denominator))
                assert all(a >= b for a, b in pairwise(prices))
                print(*prices, file=f)


def build(name, exe):
    flags = subprocess.check_output(["pkg-config", "--cflags", "--libs", "gmpxx"], text=True)
    subprocess.run([*shlex.split(os.environ.get("CXX", "c++")), "-std=c++17", "-O3",
                    "-Wall", "-Wextra", HERE / f"Uniform2754WorkerThree{name}.cpp",
                    *shlex.split(flags), "-o", exe], check=True)


def evaluate(work, check):
    make, solve = work / "generate", work / "solve"
    build("ProductRows", make)
    build("Product", solve)
    means, support = guard_inputs()
    assert len(means) == 16 and len(support) == 3
    rows = generate_rows(work, make)
    folded = work / "coefficients"
    bank = Bank(read_rows(rows, folded), means)
    assert hashlib.sha256(folded.read_bytes()).hexdigest() == FOLDED_SHA256
    print("rank coefficients", FOLDED_SHA256, file=sys.stderr, flush=True)
    inputs = []
    for q, u, _, _, cutoff, _ in ordinary.weights():
        path = work / f"in-{q}-{u}"
        make_input(q, u, cutoff, path, bank, support)
        inputs.append(path)
    assert len(inputs) == 84
    raw = subprocess.check_output([solve, *(["--check"] if check else []), folded, *inputs])
    assert hashlib.sha256(raw).hexdigest() == ALL_SHA256
    return raw


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the Product checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="also compute each contraction lane by lane")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all-cells", action="store_true", help="all 84 Product rows before band selection")
    mode.add_argument("--grid", action="store_true", help="40 Product rows with 44 aligned rows")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        raw = evaluate(Path(work), args.check)
    chosen = ordinary.rows_text(ordinary.product_cells(raw))
    result = ordinary.grid(raw) if args.grid else raw if args.all_cells else chosen
    print("output", len(result.splitlines()), "rows", hashlib.sha256(result).hexdigest(), file=sys.stderr)
    sys.stdout.buffer.write(result)


if __name__ == "__main__":
    main()
