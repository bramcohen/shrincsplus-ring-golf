"""Bound terminal prices with upward-rounded integer arithmetic."""
import argparse
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
from collections import Counter, defaultdict
from math import ceil
from fractions import Fraction
from hashlib import sha256
from itertools import product

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeMenu import table, DEN
from Uniform2754WorkerThreeMenuRank import all_ranks
from Uniform2754WorkerThreeMenuGuide import policy_bytes
from Uniform2754WorkerThreeMenuRows import cook, early, first, front, rear
from Uniform2754WorkerThreeSixEntry import mask_rows
from Uniform2754WorkerThreeSixRank import group
from Uniform2754WorkerThreeWalk import terms
from Uniform2754WorkerThreeWalkFees import selected
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, weight, scale
from Uniform2754WorkerThreeSixPrefix import D, degree_rows, dense, marks, streams


def bound(n, d=1):
    """Normalize a nonnegative rational to two integers m,e with n/d <= m*2**e."""
    assert n >= 0 and d > 0
    if not n:
        return "0 0"
    shift = n.bit_length() - d.bit_length() - 63
    if shift >= 0:
        a, b = n, d << shift
    else:
        a, b = n << -shift, d
    if a < b << 63:
        a <<= 1
        shift -= 1
    m = -(-a // b)
    if m == 1 << 64:
        m >>= 1
        shift += 1
    assert 1 << 63 <= m < 1 << 64
    return f"{m} {shift}"


def reserve(f):
    location = f.tell()
    print(" " * 20, file=f)
    return location


def fill_count(f, location, count):
    assert 0 <= count < 2**31
    end = f.tell()
    f.seek(location)
    f.write(f"{count:20d}")
    f.seek(end)


def emit_map(data, f):
    # Stream large rows to the scratch file. Only the count needs backpatching.
    location = reserve(f)
    count = 0
    for k, v in data:
        print(*k, v, file=f)
        count += 1
    fill_count(f, location, count)


def output(q, f):
    """Write the rank, menu, transition and initial mass tables for one load."""
    minimum = 2 if q <= 7 else int(q <= 19)
    print(q, minimum, file=f)
    print("load", q, "policy", sha256(policy_bytes(q)).hexdigest(), flush=True)
    tab = table(q)
    for j in range(min(q, 5) + 1):
        for y in range(q - j + 1):
            print(bound(tab[j, y], DEN), file=f)

    def ranks():
        for s, p, t, row in all_ranks(q - minimum):
            # j >= 6 has the same normalized sleepy price for all lengths.
            by = Counter()
            for (v, j), x in row.items():
                by[v, min(6, j)] += x
            for (v, j), x in sorted(by.items()):
                yield (s, p, t, v, j), bound(x, 1 << 500)

    emit_map(ranks(), f)

    def rears():
        limits = sorted(
            {n if n <= 5 else min(q, 10 if n <= 10 else 11) for n in range(q + 1)}
        )
        for big, rad, v in product(range(1 + int(q > 12)), range(2), range(16)):
            for limit in limits if v in (4, 8) else [0]:
                for (e, a, h), x in sorted(
                    rear(q, v, limit, 4 if rad else 2, big).items()
                ):
                    if x:
                        yield (big, rad, v, limit, e, a, h), bound(x, 1 << (42 * e))

    emit_map(rears(), f)
    rear.cache_clear()
    for big, d, k in product(range(1 + int(q > 12)), range(4), range(q + 1)):
        for mu in range(min(k, 8) + 1):
            assert all(n >= minimum and a == 0 for n, a, h in first(q, d, k, mu, big))

    def targets(c):
        groups = defaultdict(list)
        for k in range(c + 1):
            for e in range(c - k + 1):
                l = c - k - e
                for off in range(3):
                    for (r, d, m, s), v in selected(k, e, l, off).items():
                        if v:
                            groups[r, d, m].append(((k, e, l, off, s), bound(v)))
        return groups

    location = reserve(f)
    n_groups = 0
    for c in range(q - minimum + 1):
        groups = targets(c)
        # Each cache key below fixes c, so later groups cannot use these rows.
        selected.cache_clear()
        mask_rows.cache_clear()
        for (r, d, m), entries in sorted(groups.items()):
            left = []
            for big in range(1 + int(q > 12)):
                for (n, a, h), x in sorted(front(q, d, c, r, m, big).items()):
                    assert a == 0 and n >= minimum
                    if x and n <= q - c:
                        left.append(((big, n, h), bound(x, 1 << (42 * n))))
            if not left:
                continue
            print(c, r, d, len(left), len(entries), file=f)
            n_groups += 1
            for key, v in left:
                print(*key, v, file=f)
            for key, v in entries:
                print(*key, v, file=f)
        front.cache_clear()
    first.cache_clear()
    early.cache_clear()
    cook.cache_clear()
    fill_count(f, location, n_groups)

    def modes():
        for a, mode in [(1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2)]:
            for k in range(q + 1):
                for e in range(q - k + 1):
                    for l in range(q - k - e + 1):
                        for h, s, t, v in terms(
                            a, k, e, l, int(mode == 2), int(mode > 0)
                        ):
                            yield (a, mode, k, e, l, h, s, t), bound(v)

    emit_map(modes(), f)
    terms.cache_clear()
    group.cache_clear()
    for u in WIDTHS:
        for b in range(1, 8):
            print(*scale(u, b), file=f)
        for w in reversed(list(streams(u, q))):
            print(len(w), file=f)
            for state, v in w.items():
                print(*state, bound(v), file=f)
        degree_rows.cache_clear()
        dense.cache_clear()
    marks.cache_clear()
    print(-1, file=f)


def collect(q, src):
    lines = iter(src.splitlines())
    total = 0
    for u in WIDTHS:
        row = []
        for b in range(7, 0, -1):
            m, e = map(int, next(lines).split())
            assert (m == 0 and e == 0) or 1 << 63 <= m < 1 << 64
            rat = Fraction(m << max(0, e), 1 << max(0, -e))
            row.append(ceil(10**9 * weight(u, q) * rat / (D * deck(u, b, q))))
        # The root has neither arrivals nor a payable demand at block zero.
        row.append(0)
        print("stages", u, *row, "sum", sum(row))
        total += sum(row)
    assert not list(lines)
    print("upper bounds", sha256(src.encode("ascii")).hexdigest())
    print("load", q, "total", total, flush=True)
    return total


def evaluate(q, exe):
    with tempfile.TemporaryFile(mode="w+", encoding="ascii") as f:
        output(q, f)
        f.seek(0)
        result = subprocess.run(
            [exe], stdin=f, stdout=subprocess.PIPE, text=True, check=True
        )
    return collect(q, result.stdout)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loads", nargs="+", type=int, metavar="Q")
    loads = parser.parse_args().loads
    if len(set(loads)) != len(loads) or not all(3 <= q <= 28 for q in loads):
        parser.error("Choose distinct loads between three and twenty-eight")
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "price"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        source = Path(__file__).resolve().with_suffix(".cpp")
        subprocess.run(compiler + ["-O3", "-std=c++20", source, "-o", exe], check=True)
        total = sum(evaluate(q, exe) for q in loads)
    print("total in billionths of a micro-unit", total)


if __name__ == "__main__":
    main()
