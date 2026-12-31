"""Evaluate Uniform2754LatePrefixFold and check the C++ step against Python.

Run from a checkout with the published src/ files. See the accompanying
Uniform2754WorkerThreePrefixFold.md for the two outputs and the error bound.
"""
import hashlib
import argparse
import itertools
import math
import os
import re
import shlex
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
WIDTH = (16, 32, 64)


def digest(b):
    return hashlib.sha256(b).hexdigest()


Q = 2**48
HASHES = {
    "Alias29Alphabet.lean": "f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210",
    "Uniform2754LatePrefixFold.lean": "185c70b26be06a57ecc2e4a0dc6673b1674fb896c783f52484bca1e5a4f756b2",
    "Uniform2754LatePrefixQuote.lean": "431005e5414995984a23cb711ddbaefbbd7590c9e7dd29291f7f9a4b7b080c54",
    "Uniform2754LatePrefixBound.lean": "4ff8c2db8d6200c3da090ec5353cac25efbc779276364632a7cb43a487102ac3",
    "Uniform2754LatePrefixMass.lean": "b81bdabfbaac23229184fc3c26d585b8065ec6f265637466d9354a307dcfc712",
}
DECK = "d42a4372bd71250be0a9aad94950b3bc45ab9ec8e16b6c8eab4dfa787dfa3bde"


def ceil_div(x, y):
    return -(-x // y)


def offset(digits):
    index = 0
    for v in digits:
        index = 17 * index + v
    return index


@cache
def bank(b):
    # Independent four-dimensional cumulative histogram, with digit 16
    # standing for the unrestricted threshold in a coordinate.
    source = (SRC / "Alias29Alphabet.lean").read_text()
    name, size = (("top", 255), ("second", 255), ("middle", 1445), ("last", 2025))[b]
    packed = int(
        re.search(r"def " + name + r" : Nat := (0x[0-9a-fA-F]+)", source)[1], 16
    )
    raw = packed.to_bytes(2 * size, "little")
    rows = [
        (a % 16, a // 16, c % 16, c // 16)
        for a, c in zip(raw[::2], raw[1::2], strict=True)
    ]
    prefix = [0] * 17**4
    for z in rows:
        prefix[offset(v + 1 for v in z)] += 1
    for step in (1, 17, 17**2, 17**3):
        for i in range(len(prefix)):
            if (i // step) % 17:
                prefix[i] += prefix[i - step]
    assert prefix[-1] == size
    counts = Counter()
    for z in rows:
        counts[
            tuple(
                prefix[offset(v if (mask >> i) & 1 else 16 for i, v in enumerate(z))]
                for mask in range(16)
            )
        ] += 1
    return size, counts


@cache
def header():
    fields = []
    for b in range(4):
        size, counts = bank(b)
        fields.append(len(counts))
        for row, m in sorted(counts.items()):
            assert row[0] == size
            fields.extend((m, *row))
    text = " ".join(map(str, fields)) + "\n"
    assert digest(text.encode()) == DECK
    return text


@cache
def rank(t, last, masks):
    if not masks:
        return Q
    size, rows = bank(0 if t < 4 else 1 if t < 8 else 2 if t < 32 else 3)
    fail = 2 ** (t % 4) if last else 0
    required = 0
    for m in masks:
        required |= m
    signed = sum(
        (-1) ** d.bit_count()
        * sum(z * math.prod(v[m & (d | fail)] for m in masks) for v, z in rows.items())
        for d in range(16)
        if d & required == d and d & fail == 0
    )
    den = size ** (1 + len(masks))
    assert 0 <= signed <= den
    return ceil_div(Q * signed, den)


@cache
def point(u, t, d, virgin):
    l = 2**t
    count = 0 if u * l <= d else ceil_div(u * l, 2049) - l // 2049
    old = 0 if virgin or t < 9 else Q // {2049: 2048, 1024: 1024, 1023: 512}[d]
    return max(ceil_div(count * Q, (u - 1) * l), old)


def rounding_bound(n):
    states = (n + 1) ** 2 * 2 * 16 * 8 * math.comb(23, 9)
    return states * 2**9 * (n + 1) * 3 * 11 * 5


@cache
def growth(u, n, t):
    def rate(date, distance):
        return Fraction(point(u, date, distance, False), Q)

    direct = n * (rate(t, 2049) + Fraction(3, 2) * rate(t, 1024))
    pair = 5 * n * (n - 1) * rate(t + 1, 1024) * rate(t + 1, 1023)
    return 1 + direct + pair


def bounds(last=39):
    for j in range(26, last + 1):
        block = j - j % 4
        start = block - (12 if j % 4 < 2 else 8)
        for t in range(j + 1):
            flag = 1 << (max(0, t + 12 - block) // 4)
            assert flag in (1, 2, 4, 8)
            if t + 12 < block:
                assert flag == 1 and t < start and t + 8 < j
            if t >= start and flag == 1:
                assert block - 12 <= t < block - 8 and j % 4 < 2
    cases = itertools.product(WIDTH, range(last + 2), (2049, 1024, 1023), (False, True))
    rates = [point(*case) for case in cases]
    assert 0 <= min(rates) <= max(rates) <= Q // 512
    coarse = 1 + Fraction(5 * 77, 2 * 512) + Fraction(5 * 77 * 76, 512**2)
    assert coarse < Fraction(3, 2)
    assert all(1 <= growth(u, 77, t) <= coarse for u in WIDTH for t in range(last + 1))
    assert rounding_bound(77) < 2**63
    print(
        "Point checks",
        len(rates),
        "growth bound",
        coarse,
        "rounding",
        rounding_bound(77),
    )


def packed(s):
    k, r, p, f, g, active, retired = s
    marks = sorted(active) + sorted(retired)
    assert 2 * int(p) + k <= r <= 77 and 0 <= g <= 7 and f < 16
    assert len(active) <= k and len(marks) <= 9 and all(0 < a < 16 for a in marks)
    code = len(active) + sum(value * 16 ** (i + 1) for i, value in enumerate(marks))
    return f + 16 * r + 2**12 * p + 2**13 * g + 2**16 * k + 2**24 * code


def step(u, n, j, t, s, mass, centers=False):
    k, r, p, f, g, active, retired = s
    block = j - j % 4
    reset = block - (12 if j % 4 < 2 else 8)
    busy = k + 2 * p
    if t == reset:
        g = min(7, ceil_div(r - busy, 2))
        r = busy
    stale = n if g == 7 else 2 * g
    age = t if t < reset else t - reset
    flag = 2 ** (max(0, t + 12 - block) // 4)
    rebate = t + 8 >= j and f & flag == 0
    bit = 2 ** (t % 4)
    slots = (r - busy, n - r)
    last = t == j
    anon = k - len(active)

    def total(a, date, d, count):
        old = count if not a else min(stale, count)
        return old * point(u, date, d, a and t < reset) + (count - old) * point(
            u, date, d, True
        )

    def moves(i, mode):
        # Return the child fields, check, numerator and binary shift.
        serves = p and mode == 0
        center = i + (mode == 2)
        shift = k + 2
        if not p:
            factor = 4
        elif serves:
            factor = 3 if rebate else 12
        else:
            factor = 1 if rebate else 3
        if last or serves or k:
            check = "old" if last or (not serves and i == k) else "skip"
            yield center, False, 0, p, False, check, factor, shift
        if last:
            return
        for a, count in enumerate(slots):
            if count == 0:
                continue
            if a or age >= 9:
                far = total(a, t, 1024, count)
                near = total(a, t, 2049, count)
                yield center, False, a, p, True, "skip", factor * (
                    near + far
                ), shift + 49
                yield center, False, a, True, True, "leave", factor * far, shift + 48 + (
                    rebate and not p
                )
                yield center + 1, False, a, p, True, "join", factor * near, shift + 49
            if i == k and (a or age >= 8):
                inner = total(a, t + 1, 1024, count)
                for c, z in enumerate(slots):
                    rest = z - (a == c)
                    if rest > 0 and (c or age >= 8):
                        outer = total(c, t + 1, 1023, rest)
                        yield center, True, a + c, p, True, "skip", factor * inner * outer, shift + 96

    out = Counter()
    for keep in itertools.product((False, True), repeat=len(active)):
        chosen = tuple(m for m, v in zip(active, keep) if v)
        dropped = tuple(m for m, v in zip(active, keep) if not v) + retired
        for a in range(anon + 1):
            i = a + len(chosen)
            if last and i != k:
                continue
            base = mass * math.comb(anon, a)
            for mode in range(3 if p else 1):
                for center, pending, added, extra, fresh, check, num, shift in moves(
                    i, mode
                ):
                    if not num:
                        continue
                    flags = f
                    if t >= reset and (extra or (t >= block and (k or fresh))):
                        flags |= flag
                    x, y = chosen, dropped
                    if check == "old" and k <= 3:
                        x = tuple(m | bit for m in x) + (bit,) * (k - len(x))
                    if check == "join":
                        x = (bit,) + x
                    if check == "leave":
                        y = (bit,) + y
                    if t % 4 == 3 or last:
                        num *= rank(t, last, tuple(sorted(x + y)))
                        shift += 48
                        x = y = ()
                    charge = ceil_div(base * num, 2**shift)
                    recent = r + added
                    if last:
                        lo = int(bool(flags & 8 or center)) + int(bool(flags & 4))
                        hi = lo + int(bool(flags & 2))
                        for h, z in itertools.product(range(4), range(2)):
                            if min(recent, hi if j == block else lo) <= h <= min(
                                recent, hi
                            ) and z <= min(
                                int(j == block and flags & 1 != 0), recent - h
                            ):
                                offset = recent + (center * (n + 1) if centers else 0)
                                out[8 * offset + 2 * h + z] += charge
                    else:
                        out[packed((center, recent, pending, flags, g, x, y))] += charge
    return +out


def compile_program(program, *, source=None):
    inc = (
        ["-isystem", "/opt/homebrew/include"]
        if Path("/opt/homebrew/include/boost").is_dir()
        else []
    )
    subprocess.run(
        [
            *shlex.split(os.environ.get("CXX", "c++")),
            "-std=c++17",
            "-O3",
            *inc,
            source if source is not None else Path(__file__).with_suffix(".cpp"),
            "-o",
            program,
        ],
        check=True,
    )


def cases(centers=False):
    # Exercise the final word at every stop. Mix valid
    # states with stress cases that satisfy the packing invariants.
    for i, (u, n, j) in enumerate(
        itertools.product(
            WIDTH, (29, 53, 77), range(36, 44) if centers else range(26, 40)
        )
    ):
        b = j - j % 4
        start = b - (12 if j % 4 < 2 else 8)
        yield u, n, j, -1, (0, 0, False, 0, 0, (), ()), 0
        for a, t in enumerate(
            sorted(
                set(
                    (
                        0,
                        3,
                        7,
                        8,
                        9,
                        start - 1,
                        start,
                        start + 1,
                        start + 7,
                        start + 8,
                        start + 9,
                        j - 1,
                        j,
                    )
                )
            )
        ):
            if t > j:
                continue
            sel = i + 5 * a
            p = bool(sel % 2)
            k = (0, 1, 2, 3, 4, 8, n - 2 * p)[(sel // 2) % 7]
            v = n - k - 2 * p
            r = k + 2 * p + min(v, (0, 1, 3, 6, 13, 20, v)[(sel // 3) % 7])
            f = (0, 1, 2, 4, 7, 8, 12, 15)[(sel // 2) % 8]
            g = (sel // 5) % 8
            old = 2 ** (t % 4) - 1
            length = 3 * (t % 4) if sel % 3 else t % 4
            active = min(k, length, (sel // 4) % 6)
            masks = tuple(sorted((old if q % 2 else 1 for q in range(length))))
            x, y = masks[:active], masks[active:]
            weight = (1, (1 << 256) - 1, 7**77, (1 << 179) + 83, 1 << 256)[sel % 5]
            yield u, n, j, t, (k, r, p, f, g, x, y), weight


def initial(u, n):
    return {
        packed((k, k, False, 0, 0, (), ())): ceil_div(
            2**256 * math.comb(n, k) * (u - 1) ** (n - k), u**n
        )
        for k in range(n + 1)
    }


def compare(program, centers=False):
    deck = header()
    print(
        "Compressed target counts",
        *(len(bank(i)[1]) for i in range(4)),
        digest(deck.encode()),
        flush=True,
    )
    stats = Counter()
    states = list(cases(centers))
    op = "t" if centers else "T"
    asks = "".join(
        f"{op} {u} {n} {j} {t}" + (f" {packed(s)} {mass}" if t >= 0 else "") + "\n"
        for u, n, j, t, s, mass in states
    )
    raw = subprocess.check_output([program], input=deck + asks, text=True)
    for case, result in zip(states, raw.splitlines(), strict=True):
        u, n, j, t, s, _ = case
        values = list(map(int, result.split()))
        if t == j:
            assert len(values) == 8 * (n + 1) * (n + 1 if centers else 1)
            got = {i: a for i, a in enumerate(values) if a}
        else:
            assert len(values) == 1 + 2 * values[0]
            got = {i: a for i, a in zip(values[1::2], values[2::2], strict=True) if a}
        want = initial(u, n) if t < 0 else step(*case, centers=centers)
        assert want == got, case
        kind = "initial" if t < 0 else "final" if t == j else "edges"
        stats[kind] += 1
        stats["positive outputs"] += len(got)
    print("Exact agreement", dict(stats))


def validate_sources():
    if not __debug__:
        raise SystemExit("run without -O")
    for name, value in HASHES.items():
        assert digest((SRC / name).read_bytes()) == value, name


def moments(n, values):
    """d! times the degree-d coefficient divided by 2^256 * 2048^d."""
    assert len(values) == 8 * (n + 1) and min(values) >= 0
    totals = [0] * (n + 1)
    for position, v in enumerate(values):
        if not v:
            continue
        r, h, m = position // 8, (position // 2) % 4, position % 2
        assert h + m <= r <= n
        a = [1]
        for rate, count in ((8, h), (4, m), (2, r - h - m), (1, n - r)):
            for _ in range(count):
                a = [x + rate * y for x, y in zip(a + [0], [0] + a, strict=True)]
        for d, c in enumerate(a):
            totals[d] += v * c
    return [
        Fraction(v * math.factorial(d), 2**256 * 2048**d)
        for d, v in enumerate(totals)
    ]


def loss(u, n, drops):
    # The per-step edge allowance is unnecessary until the first drop.
    missing = 0
    for t, discarded in enumerate(drops):
        if missing or discarded:
            g = 1 if t == len(drops) - 1 else growth(u, n, t)
            missing = math.ceil(g * (missing + discarded)) + rounding_bound(n)
    return missing


def validate_row(u, n, j, cut):
    assert u in WIDTH and 29 <= n <= 77 and 26 <= j <= 43 and 0 <= cut <= 256


def inflate(spec, raw):
    u, n, j, cut = spec
    validate_row(*spec)
    all_values = list(map(int, raw.split()))
    assert len(all_values) == j + 1 + 8 * (n + 1) and min(all_values) >= 0
    drops = all_values[: j + 1]
    row = all_values[j + 1 :]
    assert all(v < 1 << (257 + t) for t, v in enumerate(drops))
    assert max(row) < 1 << (258 + j)
    assert all(i // 8 >= i // 2 % 4 + i % 2 for i, x in enumerate(row) if x)
    if cut == 0:
        assert not any(drops)
    error = loss(u, n, drops)
    row[-1] += 2 * error
    return row, error


def generate(program, requests, centers=False, *, stderr=None):
    """Yield the raw integer transcript for each row in order."""
    with subprocess.Popen(
        [program], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr, text=True
    ) as proc:
        try:
            proc.stdin.write(header())
            op = "r " if centers else "R "
            for spec in requests:
                validate_row(*spec)
                proc.stdin.write(op + " ".join(map(str, spec)) + "\n")
                proc.stdin.flush()
                line = proc.stdout.readline()
                if not line:
                    raise RuntimeError("empty prefix result")
                yield line
        finally:
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError("prefix evaluator failed")


def sample(program):
    # At high cuts all or almost all mass can be removed. Include the
    # reset, a last-word boundary and a different width in the test.
    requests = [(16, 29, 26, c) for c in (0, 110, 220, 256)]
    for u, n, j in ((64, 77, 32), (32, 30, 39)):
        requests.extend((u, n, j, c) for c in (160, 240, 256))
    exact = None
    for spec, raw in zip(requests, generate(program, requests), strict=True):
        row, error = inflate(spec, raw)
        prices = moments(spec[1], row)
        if spec[-1] == 0:
            assert error == 0
            exact = prices
        elif spec[:3] == (16, 29, 26):
            assert error > 0
            assert all(i <= j for i, j in zip(exact, prices, strict=True))
        print("Row", *spec, "lost mass bound", error, "SHA256", digest(raw.encode()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group()
    task.add_argument(
        "--sample",
        action="store_true",
        help="compare whole rows including an exact replay",
    )
    task.add_argument(
        "--row",
        type=int,
        nargs=4,
        metavar=("WIDTH", "LANES", "LAST", "CUT"),
        help="emit the integer transcript for this row",
    )
    args = parser.parse_args()
    validate_sources()
    with tempfile.TemporaryDirectory() as td:
        program = Path(td) / "prefix"
        compile_program(program)
        if args.row:
            spec = tuple(args.row)
            for raw in generate(program, [spec]):
                inflate(spec, raw)
                print(raw, end="")
        else:
            bounds()
            compare(program)
            if args.sample:
                sample(program)


if __name__ == "__main__":
    main()
