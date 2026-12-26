"""Integer transition rates for the late direct recurrence, for all loads through 28."""

from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import chain, product
from math import comb, perm, prod
from pathlib import Path
import subprocess
import tempfile

import Uniform2754WorkerThreeLateTail as T

MAX = 28
R = T.RADIX
SRC = T.G.fold.SRC
GEN = SRC.parent / "generators" / "late_product"
FAMILIES = ((0, 16), (1, 16), (1, 32), (1, 64), (2, 16), (3, 16))


@cache
def source():
    for path, digest in (
        (
            SRC / "Alias29Alphabet.lean",
            "f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210",
        ),
        (
            GEN / "rates.py",
            "f2444ad9183d9617c50c6724607f698b683be3745a7a6d6a6dfc6807bf49bf29",
        ),
        (
            GEN / "rategen.cpp",
            "52dbe243096de10cbded14fc6d793c49b9c9d22e9b73005ff8f6138bd5d6f240",
        ),
    ):
        assert sha256(path.read_bytes()).hexdigest() == digest, path
    import runpy

    return runpy.run_path(str(GEN / "rates.py"))["pieces"]


def short(c, i, o):
    """Expand bitsSum for an ending at offset c in the last alphabet."""
    assert 0 <= c < 4
    result = Counter()
    for m in range(i, 2 << (c), 2):
        if bool(m) != o:
            continue
        fixed = (m >> 1) | (1 << c)
        for v in range(2 << c):
            if v & fixed != fixed:
                continue
            sign = (-1) ** ((v ^ fixed).bit_count())
            for below, count in T.G.fold.bank(3)[1].items():

                def span(start):
                    a = sum(
                        (1 << (3 - j + start)) * below[v & ((1 << j) - (1 << start))]
                        for j in range(start, c + 1)
                        if not (v >> j) & 1
                    )
                    b = (1 << (start + 3 - c)) * below[v & (16 - (1 << start))]
                    return a, b

                center = span(0)
                offers = []
                for j in range(c + 1):
                    a, b = span(j + 1)
                    offers.append(
                        (a + 16 * R * (not (v >> j) & 1) + 32 * below[v & (1 << j)], b)
                    )
                offers += [(0, 0)] * (4 - len(offers))
                lo, hi = (tuple(map(sum, zip(*offers[s : s + 2]))) for s in (0, 2))
                extra = tuple(
                    (16 * R + a, b) for j, (a, b) in enumerate(offers) if m >> j & 1
                )
                key = (
                    center,
                    lo,
                    hi,
                    2 * (m & 3).bit_count(),
                    2 * (m >> 2).bit_count(),
                    extra,
                )
                result[key] += (
                    sign * count * 16 * (64 * R) ** m.bit_count() * (1 if m else 4)
                )
    return [(args, v) for args, v in result.items() if v]


def groups(f):
    for i, o in product(range(2 if f else 1), range(2)):
        if f < 6:
            b, u = FAMILIES[f]
            for t in range(3):
                yield (i, o, t), source()(u, b, i, o, t)
        else:
            yield (i, o, 0), short(f - 6, i, o)


@cache
def ceiling(de, dl):
    return max(perm(e, de) * perm(MAX - e, dl) for e in range(MAX + 1))


def allowance(terms):
    return sum(
        abs(w)
        * ceiling(de, dl)
        * max(1, sum(center), sum(lo), sum(hi)) ** (MAX - de - dl)
        * prod(map(sum, extra))
        for (center, lo, hi, de, dl, extra), w in terms
    )


BITS = 544
BYTES = BITS // 8


def compile_program(exe):
    """Use only the fixed-radix path of the existing polynomial evaluator."""
    source()
    import os
    import shlex

    flags = []
    if Path("/opt/homebrew/include/gmpxx.h").exists():
        flags = ["-I/opt/homebrew/include", "-L/opt/homebrew/lib"]
    subprocess.run(
        [
            *shlex.split(os.environ.get("CXX", "c++")),
            "-std=c++17",
            "-O3",
            *flags,
            str(GEN / "rategen.cpp"),
            "-lgmpxx",
            "-lgmp",
            "-o",
            str(exe),
        ],
        check=True,
    )


def packets(f, exe):
    """Compute full polynomials, with enough space for each signed coefficient."""
    with tempfile.TemporaryFile(mode="w+") as data:
        codes = set()
        for code, terms in groups(f):
            if not terms:
                continue
            assert code not in codes and allowance(terms) < (1 << (BITS - 1))
            codes.add(code)
            print(MAX, 3, *code, len(terms), file=data)
            for (center, lo, hi, de, dl, extra), w in terms:
                assert de + dl == 2 * len(extra) <= 8
                args = (
                    *center,
                    *lo,
                    *hi,
                    de,
                    dl,
                    len(extra),
                    *chain.from_iterable(extra),
                )
                assert all(0 <= a < 2**32 for a in args)
                print(w, *args, file=data)
        data.seek(0)
        seen = set()
        with subprocess.Popen([exe], stdin=data, stdout=subprocess.PIPE) as p:
            for line in p.stdout:
                *key, word = line.split()
                e, l, i, o, t = map(int, key)
                assert (
                    (i, o, t) in codes
                    and 0 <= e <= e + l <= MAX
                    and (e, l, i, o, t) not in seen
                )
                seen.add((e, l, i, o, t))
                kmax = MAX - e - l
                buf = int(word, 16).to_bytes((kmax + 1) * (MAX + 1) * BYTES, "little")
                for k in range(kmax + 1):
                    start = k * (MAX + 1) * BYTES
                    stop = start + (k + e + l + 1) * BYTES
                    assert not any(buf[stop : start + (MAX + 1) * BYTES])
                    row = tuple(
                        int.from_bytes(buf[j : j + BYTES], "little")
                        for j in range(start, stop, BYTES)
                    )
                    assert max(row).bit_length() < BITS
                    if any(row):
                        yield (k, e, l, i, o, t), row
            assert p.wait() == 0
        assert len(seen) == len(codes) * comb(MAX + 2, 2)


def fingerprint(f, rows):
    """Canonical integer rows. Include zero channels and unused positions."""
    r = 255 if f < 4 else 1445 if f == 4 else R
    h = sha256()
    for k in range(MAX + 1):
        for e in range(MAX - k + 1):
            for l in range(MAX - k - e + 1):
                for i, o, t in product(range(2), range(2), range(3 if f < 6 else 1)):
                    v = rows.get((k, e, l, i, o, t), (0,) * (k + e + l + 1))
                    h.update(
                        (
                            " ".join(map(str, (f, r, k, e, l, i, o, t, *v))) + "\n"
                        ).encode()
                    )
    return h.hexdigest()


class Rates:
    def __init__(self, f, rows):
        # The age transition sees only Badges.raise. For a terminal slice
        # keep both flags. For a pooled transition there is no label tag.
        fine = defaultdict(list)
        pool = defaultdict(Counter)
        self.radix = 255 if f < 4 else 1445 if f == 4 else R
        for (k, e, l, i, o, t), row in rows.items():
            d = e + l
            if f == 0:
                assert d == 0 and i == 0
            keep = k <= 3 if f >= 6 else f == 0 or k + d <= 10
            if keep:
                dst = fine[i, k, e, l]
            combined = pool[i, k, d]
            B = comb(d, e)
            for s, x in enumerate(row):
                if not x:
                    continue
                if keep:
                    dst.append((o, s, x) if f >= 6 else (o, s, 2 if t else 0, x))
                combined[o, s] += B * x
        self.fine = dict(fine)
        self.pool = {q: [(o, s, x) for (o, s), x in v.items()] for q, v in pool.items()}


def fourth(rows):
    # LastCoeff.fourth, from the last prefix family. The final output
    # position is forced in the prefix rate.
    out = {}
    for (k, e, l, i, o, t), row in rows.items():
        if not o:
            continue
        key = (k, e, l, i, int(t == 2), 0)
        old = out.get(key, (0,) * len(row))
        out[key] = tuple(
            a + (2 if t == 1 else 1) * x for a, x in zip(old, row, strict=True)
        )
    return out


def generate(trace=False, verify=False):
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "rates"
        compile_program(exe)
        ans = {}
        for f in range(9):
            rows = dict(packets(f, exe))
            if trace:
                print("Rates", f, len(rows), fingerprint(f, rows), flush=True)
            ans[f] = Rates(f, rows)
            if f == 5:
                final = fourth(rows)
                if verify:
                    assert final == dict(packets(9, exe))
                ans[9] = Rates(9, final)
                if trace:
                    print("Rates", 9, len(final), fingerprint(9, final), flush=True)
                del final
            del rows
        return ans
