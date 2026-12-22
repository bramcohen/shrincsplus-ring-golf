"""Regenerate the eight midpoint tables and the top six degree-28 rows.

The inputs are the guard ranks and the signed slot and rank formulas in
Uniform2754RimArithmetic{Guard,DefSlot,DefRank}.lean. This is a numerical
proposal, not a substitute for the kernel proof of the two contractions.
"""

import argparse
from contextlib import redirect_stdout
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import numpy as np
from collections import Counter, defaultdict
from functools import cache
from itertools import product

ROOT = Path(__file__).resolve().parents[1]


@cache
def tree(r, n):
    """Collect signed terms in RimArithmetic.tree by their branch statistics."""
    if not n:
        return {(False, 0, 0, 0): 1, (True, min(1, r), 0, max(0, r - 1)): -1}
    c = Counter()
    for (a, b, d, k), v in tree(r, n - 1).items():
        for (x, y, z, h), u in tree(r, n - 1).items():
            c[a or x, b + a, z + x, k + h + max(d, y)] += v * u
    return {k: v for k, v in c.items() if v}


@cache
def slot(h, u):
    c = Counter()
    for t in (0, 1):
        a, b = u[::-1] if t else u
        for (s, l, r, k), v in tree(h - 2, 2).items():
            out = (max(a - 1, 0), l)
            c[(s, b == 0, a == 0), out[::-1] if t else out, k + max(r, b - 1)] += v
    return {k: v for k, v in c.items() if v}


@cache
def rows(h, u):
    """Group four slots by pattern, sorting the output cut by symmetry."""
    c = {((), u, 0): 1}
    for i in range(h, h - 4, -1):
        d = Counter()
        for (p, v, k), w in c.items():
            for (s, z, e), x in slot(i, v).items():
                d[p + (s,), z, k + e] += w * x
        c = {k: v for k, v in d.items() if v}
    d = defaultdict(Counter)
    for (p, v, k), w in c.items():
        d[p][tuple(sorted(v)), k] += w
    return {
        p: {i: v for i, v in l.items() if v} for p, l in d.items() if any(l.values())
    }


words = [z for z in product(range(8), repeat=4) if sum(z) == 12]
ws = {word: (i + 1) * 2025 // 315 - i * 2025 // 315 for i, word in enumerate(words)}


@cache
def counts(m):
    c = Counter()
    for w, v in ws.items():
        for sub in product(
            *(range(a + 1, 9) if (m >> i) & 1 else (8,) for i, a in enumerate(w))
        ):
            c[sub] += v
    return c


@cache
def atoms(p):
    """Group equal (a,b,x,y) tuples from the 315 rank words."""
    result = Counter()
    mask = sum(int(x[0]) << i for i, x in enumerate(p))
    for word, weight in ws.items():

        def lose(i, j):
            m = mask & ((1 << j) - (1 << i))
            return counts(m)[tuple(x if m >> k & 1 else 8 for k, x in enumerate(word))]

        def exits(i):
            return sum(lose(i, j) << (3 - j) for j in range(i, 4) if not p[j][0])

        a, b = exits(0), lose(0, 4)
        x = sum(
            (8 * lose(i, i + 1) + 16200 * (not s)) * h
            + (16200 + (exits(i + 1) << i)) * v
            for i, (s, h, v) in enumerate(p)
        )
        y = sum((lose(i + 1, 4) << i) * v for i, (s, h, v) in enumerate(p))
        result[a, b, x, y] += weight
    return result


def jobs():
    early = rows(9, (0, 0))
    yield (9, (0, 0)), early
    for u in sorted({u for d in early.values() for u, k in d}):
        yield (5, u), rows(5, u)


N = 2049
weights = []
for i, j, w in re.findall(
    r"⟨(\d+),(\d+),(\d+)⟩",
    (ROOT / "src/Uniform2754RimArithmeticGuard.lean").read_text(),
):
    weights.extend([(int(i), int(j), 22 - int(i) - int(j))] * int(w))
assert len(weights) == 255


def guard_counts():
    ranks = np.array(weights)
    a, b, c = np.tile(ranks, (4, 1)).T
    u, v = np.arange(1020) // 510, np.arange(1020) // 255 % 2
    cuts = [(l, r) for l in range(3) for r in range(3)]
    out = {p: Counter() for p in cuts}
    for (i, j, k), wt in Counter(map(tuple, ranks)).items():
        for A, B in product(range(2), repeat=2):

            def blocked(mid, opp):
                leaf = (2 * mid + v) % N
                sib = (2 * mid + 1 - v) % N
                s = (leaf == 2 * A + 1 - B) | ((sib == 2 * A + 1 - B) & (b >= j))
                t = ((leaf == 2 * A + B) & (c >= k)) | (
                    (sib == 2 * A + B) & (b == 13) & (k == 0)
                )
                r = (mid == 1 - A) | ((opp == 1 - A) & (a >= i))
                x = r | (((2 * (1 - A) - 2 * mid) % N) <= 1)
                y = r | (((2 * (1 - A) + 1 - 2 * mid) % N) <= 1)
                p = np.bincount((s + 2 * t + 4 * x + 8 * y).astype(int), minlength=16)
                for d in range(4):
                    q = p.reshape(-1, 2, 1 << d)
                    q[:, 1] += q[:, 0]
                return p[::-1]

            center = blocked(u, 1 - u)
            first = [
                blocked((2 * x + u) % N, (2 * x + 1 - u) % N) for x in [1024, 1025]
            ]
            second = [
                blocked(np.full(1020, x), x + 1 - 2 * u) for x in (1024, 1025, 1026)
            ]
            for l, r in cuts:
                total = (
                    second[1]
                    + (l == 0) * first[0]
                    + (r == 0) * first[1]
                    + (l < 2) * second[0]
                    + (r < 2) * second[2]
                )
                for d in range(16):
                    out[l, r][int(center[d]), int(total[d])] += (
                        int(wt) * (-1) ** d.bit_count()
                    )
    return {p: [(a, b, w) for (a, b), w in z.items() if w] for p, z in out.items()}


def guards(n):
    t = guard_counts()
    result = {}
    for key, vals in t.items():
        table = np.zeros((n + 1, n + 1), dtype=object)
        for a, b, w in vals:
            for i in range(n + 1):
                f = w * a**i
                for j in range(n - i + 1):
                    table[i, j] += f * b**j
        for i in range(n + 1):
            for j in range(n - i + 1):
                table[i, j] *= 1020 ** (n - i - j)
        result[key] = table
    return result


def write_input(boundaries=None):
    g = guards(28)
    for key, t in sorted(g.items()):
        assert t[0, 0] == t[0, 1] == 0 and t[1, 0] == 2320 * 1020**27
        assert all(
            t[i, j] == g[key[::-1]][i, j] for i in range(29) for j in range(29 - i)
        )
        print(*key)
        for i in range(29):
            print(*t[i, : 29 - i])
    for height in [5, 9]:
        stages = [(u, d) for (h, u), d in jobs() if h == height]
        hist = defaultdict(list)
        for (a, b), d in stages:
            for p, r in d.items():
                hist[p].append((10 * a + b, r))
        print(len(hist))
        for p, rr in sorted(hist.items()):
            zs = atoms(p)
            if boundaries is None:
                print(len(zs), len(rr))
            else:
                print(len(zs), len(rr), int(p in boundaries[height]))
            for z, w in zs.items():
                print(*z, w)
            for index, r in rr:
                print(index, len(r))
                for ((a, b), d), v in r.items():
                    print(10 * a + b, d, v)


def emit(output, out):
    values = {}
    for line in output.splitlines():
        u, c, h, z = map(int, line.split())
        assert (u, c, h) not in values
        values[u, c, h] = z
    assert len(values) == 8 * 435 + 159
    lines = [
        "-- Generated by generators/Uniform2754WarmReplay.py and Uniform2754WarmReplay.cpp",
        "-- from src/Uniform2754RimArithmetic{Guard,DefSlot,DefRank}.lean.",
        "import Uniform2754RimArithmeticDefCore",
        "namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmGrid",
        "set_option maxRecDepth 16000",
        "set_option maxHeartbeats 6000000",
    ]
    names = []

    def row(u, c):
        name = f"g{u:02}_{c}"
        entries = [hex(values[u, c, h]) for h in range(29 - c)]
        lines.append(f"private def {name} : List ℤ := [" + ",".join(entries) + "]")
        return name

    for j in range(4):
        for i in range(j + 1):
            for c in range(29):
                names.append("[]" if i == j and i >= 2 else row(10 * i + j, c))
    top = [row(99, c) for c in range(6)]
    lines.extend(
        [
            "def grid : List (List ℤ) := [" + ",".join(names) + "]",
            "def output : List (List ℤ) := [" + ",".join(top) + "]",
            "def midpoint : Moments := fun v c h =>",
            "  let i := min v.1 v.2",
            "  let j := max v.1 v.2",
            "  ((grid[(j*(j+1)/2+i)*29+c]?).getD [])[h]?.getD 0",
            "def target (c h : ℕ) : ℤ := ((output[c]?).getD [])[h]?.getD 0",
            "end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmGrid",
        ]
    )
    path = out / "Uniform2754WarmReplayGrid.lean"
    out.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n")
    print(sha256(path.read_bytes()).hexdigest(), path.name, sep="  ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--gmp", type=Path, help="optional GMP installation prefix")
    args = parser.parse_args()
    with TemporaryDirectory() as td:
        exe = Path(td) / "replay"
        cpp = Path(__file__).with_suffix(".cpp")
        flags = (
            [] if args.gmp is None else [f"-I{args.gmp}/include", f"-L{args.gmp}/lib"]
        )
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                *flags,
                str(cpp),
                "-lgmpxx",
                "-lgmp",
                "-o",
                str(exe),
            ],
            check=True,
        )
        data = Path(td) / "input"
        with data.open("w") as f, redirect_stdout(f):
            write_input()
        with data.open() as f:
            result = subprocess.run(
                [str(exe)], stdin=f, stdout=subprocess.PIPE, check=True, text=True
            )
        emit(result.stdout, args.out)


if __name__ == "__main__":
    main()
