"""Independent FinalDate price calculation on the grouped prefix transcript.

Run with python3 -I -B. The only project code reused generates the raw prefix.
"""

import argparse
import ast
import re
import shutil
import sys
from math import ceil, comb as C, factorial as fac
from hashlib import sha256
from tempfile import TemporaryDirectory
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from collections import Counter

Q = 2048
R = 2**48
A = 2025 * 32400**8


def src(name):
    return (Path(__file__).resolve().parents[3] / "src" / (name + ".lean")).read_text()


caps = [
    ast.literal_eval(x)
    for x in re.findall(r"\[[0-9, ]+\]", src("Uniform2752LargeDateCaps"))
    if x.count(",") == 16
]
assert len(caps) == 24


@cache
def weight(k, n):
    pool = ast.literal_eval(
        re.search(r"if k = %d then (\[[0-9, ]+\])" % k, src("Alias29Pooled"))[1]
    )
    z1 = 4992
    zm = 2**18 * z1 * 2160 - 36 * 614407 - 512 * 36 * 82 - 512 * z1 * 12
    return F(
        2**38
        * 10**6
        * (299520, 105984, 3200)[k]
        * pool[n]
        * 39
        * 135
        * 255**15
        * (2**62 // 255**6)
        * 4002
        * (745, 820, 828)[k],
        2**248 * 29 * zm,
    )


def loss(u, n, drops):
    """Propagate the discarded mass using integer numerators over R squared."""

    def point(t, d):
        L = 1 << t
        num = 0 if u * L <= d else (u * L + 2048) // 2049 - L // 2049
        return max(
            -(-num * R // ((u - 1) * L)),
            0 if t < 9 else R // {2049: 2048, 1024: 1024, 1023: 512}[d],
        )

    rounding = (n + 1) ** 3 * 256 * C(23, 9) * 512 * 33 * 5
    err = 0
    for t, x in enumerate(drops):
        if not (err + x):
            continue
        g = R * R
        if t + 1 < len(drops):
            direct = 2 * point(t, 2049) + 3 * point(t, 1024)
            pair_rate = point(t + 1, 1024) * point(t + 1, 1023)
            g += n * R * direct // 2 + 5 * n * (n - 1) * pair_rate
        err = (g * (err + x) + R * R - 1) // (R * R) + rounding
    return err


@cache
def routes(H):
    """Forward paths keyed by previous test and degree at the next uncovered site."""
    end = 2**H
    dp = [Counter() for _ in range(end)]
    dp[0][-1, 0] = 1
    out = Counter()
    for x, layer in enumerate(dp):
        for g in range(H):
            s = end >> (g + 1)
            mid = ((x + s) // (2 * s)) * (2 * s)
            a, b = max(0, mid - s), min(end, mid + s)
            for (prev, d), count in layer.items():
                if a <= prev or d >= 45:
                    continue
                if b == end:
                    out[d + 1, g] += count
                else:
                    dp[b][x, d + 1] += count
    return out


I = {
    (int(a), int(b)): int(x) * 1020 ** (4 - int(a) - int(b))
    for a, b, x in re.findall(r"\| (\d+),(\d+) => (\d+)", src("Alias29PinAllInvoice"))
}
assert len(I) == 15


@cache
def block():
    """Compute the strict rank counts directly on each projection of the alphabet."""
    packed = int(
        re.search(r"def last : Nat := (0x[0-9a-fA-F]+)", src("Alias29Alphabet"))[1], 16
    )
    words = [
        tuple((packed >> (16 * j + 4 * i)) & 15 for i in range(4)) for j in range(2025)
    ]
    assert packed.bit_length() <= 16 * 2025
    cdf = {}
    for m in range(16):
        axes = [i for i in range(4) if m >> i & 1]
        dist = Counter(tuple(w[i] for i in axes) for w in words)
        for v in dist:
            cdf[m, v] = sum(
                x for z, x in dist.items() if all(a < b for a, b in zip(z, v))
            )
    ans = Counter()
    for w in words:
        f = [cdf[m, tuple(w[i] for i in range(4) if m >> i & 1)] for m in range(16)]
        for m in range(16):
            a = b = c = d = 0
            for start in range(5):
                for stop in range(start, 5):
                    if m >> stop & 1:
                        continue
                    free = max(0, 3 - stop) + max(0, start - 1)
                    x = f[m & ((1 << stop) - (1 << start))] << free
                    if not start:
                        if stop == 4:
                            b += x
                        else:
                            a += x
                    elif stop == 4:
                        d += x
                    else:
                        c += x
            c += 8 * sum(
                (0 if m >> i & 1 else 2025) + f[m & (1 << i)] for i in range(4)
            )
            ans[m.bit_count(), a, b, c, d] += 1
    return ans


@cache
def direct(k, t):
    """Multiply by one linear factor per slot. Invert masks before checking positivity."""
    v = Counter()
    for (m, a, b, c, d), z in block().items():
        poly = [z]
        for lo, hi in [(a, b)] * k + [(c, d)] * t:
            poly = [lo * x + hi * y for x, y in zip(poly + [0], [0] + poly)]
        for l in range(m + 1):
            for i, x in enumerate(poly):
                v[i, l] += x * (-1) ** (m - l) * C(m, l)
    assert min(v.values()) >= 0 and sum(v.values()) == 2025 * 32400 ** (k + t) * 6**t
    return [(i, l, x * 32400 ** (8 - k - t)) for (i, l), x in v.items() if x]


@cache
def rho(l, r):
    if not l:
        return int(not r)
    return sum(
        rho(l - 1, r - i)
        * ([0, 1, 1, 3, 8, 27, 84][i] if i < 7 else 4**i * 280000 // 1048576)
        for i in range(1, r + 1)
    )


@cache
def charge(i, l, r):
    return sum(
        x * C(i, u) * C(r, v) * fac(r - v) * rho(l, r - v)
        for (u, v), x in I.items()
        if v <= r
    )


@cache
def due(s, k, b):
    if s == 44:
        return I.get((k, b), 0)
    return sum(
        C(b, t)
        * (
            sum(x * charge(i, l, b - t) for i, l, x in direct(k, t))
            if k + t <= 8
            else A * 6**t * max(charge(k + t, l, b - t) for l in range(5))
        )
        for t in range(b + 1)
    )


@cache
def basket(s, old, new, i, b, truncate):
    if old + new == 0:
        return due(s, i, b)
    x, y = (4, 16) if new else (1, 1)
    args = s, old - int(not new), max(0, new - 1)
    if truncate and i + b == 4:
        return (Q + x) * basket(*args, i, b, truncate)
    return (
        (Q + x * (s == 44)) * basket(*args, i, b, truncate)
        + x * basket(*args, i + 1, b, truncate)
        + y * basket(*args, i, b + 1, truncate)
    )


@cache
def pair(j, n, a, c, truncate=False):
    """Contract all center factors together by the binomial theorem."""
    s = 40 if j < 40 else 44
    assert not truncate or s == 44
    J = Q >> (s - j - 1)
    return tuple(
        sum(
            C(c, i)
            * J**i
            * (Q - J * (s == 40)) ** (c - i)
            * basket(s, n - a, a - c, i + r, 0, truncate)
            for i in range(min(c, 4 - r) + 1 if truncate else c + 1)
        )
        for r in range(2)
    )


@cache
def coeff(n, a, h, z):
    e = [1]
    for x in [1] * (n - a) + [2] * (a - h - z) + [4] * z + [8] * h:
        e = [i + x * v for i, v in zip(e + [0], [0] + e)]
    return e


def check(spec, line):
    u, n, j, cut = spec
    vals = list(map(int, line.split()))
    k = (16, 32, 64).index(u)
    w = weight(k, n)

    drop, Y = vals[: j + 1], vals[j + 1 :]
    assert len(Y) == 8 * (n + 1) ** 2 and min(vals) >= 0
    s = 40 if j < 40 else 44
    D = 1 << (s - 1 - j)
    sums = [[0] * 3 for _ in range(n + 1)]
    for idx, v in enumerate(Y + [2 * loss(u, n, drop)]):
        if not v:
            continue
        if idx == len(Y):
            p, r = map(max, zip(*(pair(j, n, n, c) for c in range(n + 1))))
            a, h, z = n, 3, 1
        else:
            c, a = divmod(idx // 8, n + 1)
            h, z = divmod(idx % 8, 2)
            assert c <= a and h + z <= a
            p, r = pair(j, n, a, c)
        for d, e in enumerate(coeff(n, a, h, z)):
            sums[d][0] += v * e
            sums[d][1] += v * e * p
            sums[d][2] += v * e * r
    total = Counter()
    for (d, g), m in routes(45 - j).items():
        if not 3 <= d <= n:
            continue
        base, p, r = sums[d]
        if s == 40 and d >= 11:
            term = F(2 * base, Q**d) * min(1, F(2 * n, 2 ** (45 - j)))
        else:
            off = 0 if j == 39 else D - int(j < 39 and g == 0)
            term = F(
                (p * off + r * 2**g) * (1 + int(d >= 11)),
                D * Q ** (n + d) * 1020**5 * (A if s == 40 else 1),
            )
        total[min(d, 11)] += m * fac(d) * term
    result = [ceil(total[d] * w / 2**256) for d in range(3, 12)]
    assert sum(result) == caps[3 * (j - 36) + k][n - 29], (
        u,
        n,
        j,
        result,
        caps[3 * (j - 36) + k][n - 29],
    )
    return k, n, j, *result


def specs():
    for n in range(29, 46):
        for k in range(3):
            w = weight(k, n)
            cut = max(
                0, min(256, 239 - w.numerator.bit_length() + w.denominator.bit_length())
            )
            for j in range(36, 44):
                yield 16 << k, n, j, cut


def check_truncation():
    """Check the support cutoff on the whole grid, including empty census cells."""
    for truncate in (False, True):
        terms = 0
        for j in range(40, 44):
            for n in range(29, 46):
                for a in range(n + 1):
                    for c in range(a + 1):
                        v = pair(j, n, a, c, truncate)
                        if truncate:
                            assert v == pair(j, n, a, c, False)
                        terms += sum(
                            min(c, 4 - r) + 1 if truncate else c + 1 for r in range(2)
                        )
        print("Truncated" if truncate else "Full", basket.cache_info().currsize, terms)
        basket.cache_clear()
    pair.cache_clear()


def unpack(key):
    """Inverse of PrefixFold.packed on the nonterminal layers."""
    masks = []
    digits = key >> 28
    while digits:
        masks.append(digits & 15)
        digits >>= 4
    split = (key >> 24) & 15
    return (
        (key >> 16) & 255, (key >> 4) & 255, (key >> 12) & 1,
        key & 15, (key >> 13) & 7, tuple(masks[:split]), tuple(masks[split:]),
    )


def python_rows(fold, requests):
    """Replay with Python integers only, preserving the spaces in the raw digest."""
    for u, n, j, cut in requests:
        fold.validate_row(u, n, j, cut)
        layer = fold.initial(u, n)
        drops = []
        for t in range(j + 1):
            drop, out = 0, Counter()
            for key, mass in layer.items():
                assert 0 < mass < 1 << (257 + t)
                if mass < 1 << cut:
                    drop += mass * (5 if key & 4096 else 1)
                    continue
                state = unpack(key)
                assert fold.packed(state) == key
                out.update(fold.step(u, n, j, t, state, mass, centers=True))
            assert drop < 1 << (257 + t)
            drops.append(drop)
            layer = out
        size = 8 * (n + 1) ** 2
        assert all(0 <= i < size for i in layer)
        yield " ".join(map(str, drops + [layer[i] for i in range(size)])) + " \n"


def audit(rows):
    raw, prices = sha256(), sha256()
    dates = Counter()
    for spec, line in zip(specs(), rows, strict=True):
        raw.update(line.encode())
        row = check(spec, line)
        dates[row[2]] += sum(row[3:])
        prices.update((" ".join(map(str, row)) + "\n").encode())
    print(raw.hexdigest(), prices.hexdigest())
    print(*[dates[j] for j in range(36, 44)], sum(dates.values()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import Uniform2754WorkerThreePrefixFold as fold

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--python", action="store_true",
        help="use Python integers without compiling the prefix helper",
    )
    args = parser.parse_args()
    check_truncation()
    if args.python or not shutil.which("c++"):
        audit(python_rows(fold, specs()))
    else:
        with TemporaryDirectory() as tmp:
            program = Path(tmp) / "prefix"
            fold.compile_program(program, standalone=True)
            audit(fold.generate(program, list(specs()), centers=True))
