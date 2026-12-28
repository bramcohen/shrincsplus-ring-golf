"""First cold payments for the eight unaligned cells with cut 8."""

import argparse
import importlib.util
import tempfile
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, factorial, lcm, perm
from pathlib import Path
from unittest.mock import patch


def load(name):
    file = Path(__file__).with_name(name + ".py")
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


F = load("Uniform2754WorkerThreeFirstUse")
S = 1 << 240


def check_delay():
    sites = [{(start + z) % F.MOD
              for y in range(1 << h)
              for start, width in F.destinations(y, h, 0)
              for z in range(width)} for h in range(10)]
    count = 0
    for a in range(8):
        for x in range((1 << a) // 2 + 1):
            marker = ((2 << a) - 1 - 1024 - x) % F.MOD
            for h in range(9 + int(x > 0)):
                size = 1 << abs(h - a)
                if h >= a:
                    assert all((marker * size + z) % F.MOD not in sites[h] for z in range(size))
                else:
                    assert all((marker - y * size) % F.MOD >= size for y in sites[h])
                count += 1
    print("extra delay cases", count)


@cache
def profiles(delta, bit):
    def lane(y, first):
        caps = [F.hits(y >> (12 - h), h, first) for h in range(first + 4, 13)]
        return tuple(max(1, *values) for values in zip(*caps)) if caps else (1,) * 5

    return Counter(tuple(lane(y, delta + shift) for shift in (0, 4, 8))
                   for y in range(bit * 2048, (bit + 1) * 2048))


@cache
def named(j, index, send):
    result = Counter()
    for s, roles in enumerate(F.SHAPES):
        if j + index < 6 and s != 2:
            continue
        bits = (0, 1) if s == 1 else (send,)
        for bit in bits:
            for (b, c, d), count in profiles(7 - j, bit).items():
                poly = Counter({(0, 0, 0): Q(count, 2048 * len(bits))})
                for r in roles:
                    for (l, y, z), v in list(poly.items()):
                        poly[l + 1, y, z] += v * b[r] * F.PEAK
                        poly[l, y + 1, z] += v * c[r] * F.PEAK
                        poly[l, y, z + 1] += v * d[r] * F.PEAK
                result.update(poly)
    return result


def check_profiles():
    lengths = []
    for delta in (1, 2, 3):
        for bit in (0, 1):
            values = profiles(delta, bit)
            assert sum(values.values()) == 2048
            assert all(d == (1,) * 5 for b, c, d in values)
            lengths.append(len(values))
    assert lengths == [4, 3, 4, 3, 6, 4]
    for j in (4, 5, 6):
        for index in range(3):
            if j + index < 5:
                continue
            for send in (0, 1):
                poly = named(j, index, send)
                assert len(poly) == 20
                assert poly[0, 0, 0] == (3 if j + index >= 6 else 1)
    assert named(6, 0, 0)[1, 0, 0] == Q(49, 2048)
    assert named(6, 0, 1)[1, 0, 0] == Q(33, 2048)
    print("profiles by lag and carrier turn", *lengths)


def matrices(restarts, worker):
    original = restarts.paths
    first = restarts.matrix(worker, 0, 6, 1, 0)
    columns = {}

    def split(d, j, index):
        for row in original(d, j, index):
            kind, _, _, sends, _, _ = row
            if kind != 2 or bool(sends) == bool(send):
                yield row

    with patch.object(restarts, "paths", split):
        for send in (0, 1):
            for j, index in restarts.CELLS:
                columns[send, j, index] = [restarts.matrix(worker, 4, j, index, e)
                                           for e in range(8 - j)]
    return first, columns


def ordinary(restarts, index):
    outer = sum(restarts.first(index, v) for v in range(7 - index, 8))
    a, p = Q(1, 512), F.PEAK
    return ((1, restarts.first(index, 8) + outer * a, p + outer * a, p + outer * a, p + outer * p),
            (1, a, a, p, p),
            (1, 0, a, a, p))


@cache
def extra(restarts, i, j, index, e, release):
    shapes = restarts.P.shapes
    weights = [Q(0)] * 5
    for atom in shapes.SHAPES:
        if atom[0] != e or not shapes.eligible_s(i + 4, j, 2, index, atom):
            continue
        assert atom[1] is not None
        a, x = atom[1]
        h = j + 1 + e + a
        if release and h - release < 9:
            continue
        site = Q(1, 512) if release else restarts.first(index, h)
        mass = site * shapes.fraction_s(i + 4, j, atom)
        weights[0] += mass
        for lane, low in enumerate((12, 16, 20), 2):
            gap = max(9 + int(x > 0) - a, low - h)
            weights[lane] += mass * Q(1, 1 << min(11, gap))
    return tuple(weights)


def scaled(table):
    result = {}
    for key, v in table.items():
        _, a, b, c, d = key
        assert v >= 0
        result[key] = ceil(S * v * factorial(a) * factorial(b) * factorial(c) * factorial(d))
    return result


def settle(restarts, i, j, index, ends, table, send):
    names = named(j, index, send)
    den = lcm(*(x.denominator for x in names.values()))
    monomials = [(l, y, z, int(x * den)) for (l, y, z), x in names.items()]
    rates = ordinary(restarts, index)

    @cache
    def finish(k, a, b, c, d):
        amount = sum(v * table.get((k, a, b + l, c + y, d + z), 0)
                     for l, y, z, v in monomials)
        return (amount + den - 1) // den

    def assign(weights, state, a, b, c, d):
        lanes = ((a, b, c, d), (a + 1, b, c, d), (a, b + 1, c, d), (a, b, c + 1, d),
                 (a, b, c, d + 1))
        return sum(p * value(*state, *counts) for p, counts in zip(weights, lanes) if p)

    @cache
    def value(k, u, x, g, a, b, c, d):
        if u:
            rate, rest = rates[0], (k, u - 1, x, g)
        elif x:
            rate, rest = rates[1], (k, 0, x - 1, g)
        elif g:
            rate, rest = rates[2], (k, 0, 0, g - 1)
        else:
            return finish(k, a, b, c, d)
        return ceil(assign(rate, rest, a, b, c, d))

    def close(e, k, u, x, g):
        if not e:
            return value(k, u, x, g, 0, 0, 0, 0)
        amount = 0
        for n, release, state in ((u, 0, (k, u - 1, x, g)), (x, 1, (k, u, x - 1, g)),
                                  (g, 5, (k, u, x, g - 1))):
            if n:
                rate = extra(restarts, i, j, index, e, release)
                amount += n * assign(rate, state, 0, 0, 0, 0)
        return ceil(amount)

    rows = restarts.P.rows
    scale = rows.weight(i, index) * rows.unit_cap(index) * perm(i + 4, 3) / (S * S * 2048**3)
    assert isinstance(scale, Q)
    sums = [scale * sum(v * close(e, *key) for key, v in end.items()) for e, end in enumerate(ends)]
    value.cache_clear()
    finish.cache_clear()
    return sums


def price(restarts, i, j, index, first, columns, table):
    shapes = restarts.P.shapes
    for e in range(8 - j):
        assert (shapes.needed(i + 4, j, e) > 0) == bool(e)
    assert tuple(shapes.near(s) for s in range(3)) == (1, 0, 1)
    totals = [Q(0)] * (8 - j)
    for send in (0, 1):
        ends = [restarts.prefix(i, index, first, m) for m in columns[send, j, index]]
        pieces = settle(restarts, i, j, index, ends, table, send)
        totals = [a + b for a, b in zip(totals, pieces)]
    return totals


def report(restarts, i, first, columns, table):
    rows = restarts.P.rows
    booked = used = excess = 0
    base = Q(0)
    for j, index in restarts.CELLS:
        sums = price(restarts, i, j, index, first, columns, table)
        book = rows.read_interior(rows.WORD[i], j, index)
        tick = ceil(F.TICKS * sum(sums))
        print(i, j, 16 << index, book, tick, *(ceil(F.TICKS * x) for x in sums), flush=True)
        booked += book
        used += tick
        excess += max(0, tick - book)
        base += sums[0]
    print("row", i, booked, used, ceil(F.TICKS * base), excess, flush=True)


def replay(indices):
    restarts = load("three_grid_restarts")
    assert S == restarts.S and len(restarts.CELLS) == 8
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "words")
        restarts.P.M.compile_words(exe)
        with restarts.P.M.processor(exe) as worker:
            first, columns = matrices(restarts, worker)
    print("i j w booked upper contributions_by_e")
    print("row i booked upper zero_restart sum_positive_excess")
    for i in indices:
        report(restarts, i, first, columns, scaled(restarts.suffix(i)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    runs = parser.add_mutually_exclusive_group()
    runs.add_argument("--pilot", action="store_true", help="replay row 6")
    runs.add_argument("--rows", nargs="+", type=int, choices=range(11), help="replay these rows")
    args = parser.parse_args()
    check_delay()
    check_profiles()
    if args.pilot or args.rows:
        replay([6] if args.pilot else args.rows)
