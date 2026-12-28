"""Direct return fees through word 28 and their effect at the cut at 8."""

import argparse
import importlib.util
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache, partial
from math import ceil, comb, factorial, lcm
from pathlib import Path
from unittest.mock import patch


def load_replay():
    file = Path(__file__).with_name("Uniform2754WorkerThreeRestarts.py")
    spec = importlib.util.spec_from_file_location("early", file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


E = load_replay()
S = E.S


def powers(t, fresh, returned, v):
    unit = max(0, t - fresh)
    d = min(v, max(unit, v - returned))
    return d, max(0, unit - d)


def factor(t, fresh, returned, v):
    d, rest = powers(t, fresh, returned, v)
    return Q(3**d, 1 << (2 * d + rest))


def check_factors():
    count = 0
    for t in range(30):
        for r in range(30 - t):
            for v in range(t + r + 1):
                for a in range(t + 1):
                    best = max(3**d * 4**(t - d) >> max(0, t - a - d)
                               for d in range(max(0, v - r), min(t, v) + 1))
                    d, rest = powers(t, a, r, v)
                    assert 0 <= d <= min(t, v) and d >= v - r
                    assert factor(t, a, r, v) * 4**t == best
                    assert 2 * d + rest <= 2 * t
                    count += 1
    print("return factors", count)


def check_gaps():
    count = 0
    for radius, gap in ((1, 10), (2, 9)):
        for h in range(gap):
            lo = radius << h
            width = 1 << h
            for y in range(width):
                assert all(not E.F.overlaps(lo, width, site, size)
                           for site, size in E.F.destinations(y, h, 0))
                count += 1
    for h in range(9, 45):
        bound = 1 << min(11, h)
        assert Q(ceil(Q(1 << h, 2049)), 1 << h) <= Q(1, bound)
    print("release and target cases", count)


def shift_rows(H, table):
    shifts = Counter()
    for (i, a, b, c, d), price in table.items():
        for u in range(c + 1):
            for v in range(d + 1):
                w = price * comb(c, u) * comb(d, v) * 3**(H - v)
                for j in range(b + 1):
                    h = j + u + v
                    shifts[i, h, v, a, b - j, c + d - u - v] += w * factorial(h) * comb(b, j)
    by = defaultdict(list)
    for (i, h, v, x, y, z), pay in shifts.items():
        by[i, h, v].append((x + y + z, x, y, z, pay))
    for terms in by.values():
        terms.sort()
    return by


def roll(H, table, supply):
    by = shift_rows(H, table)
    scale = lcm(*(w.denominator for bins in supply.values() for w in bins.values()))
    out = Counter()
    for i, bins in supply.items():
        local = Counter()
        for (k, a, m, e, r), mass in bins.items():
            w = mass.numerator * (scale // mass.denominator)
            assert w >= 0
            for t in range(k + a - i + 1):
                h = r + t
                amount = w * comb(k + a - i, t)
                for v in range(h + 1):
                    if (i, h, v) in by:
                        d, rest = powers(t, a, r, v)
                        shift = 11 * H - 9 * t - 2 * d - rest
                        local[h, v, k, a + e, m - e] += amount * 3**d << shift
        for (h, v, k, a, b), price in local.items():
            left = H - k - a - b
            for size, x, y, z, pay in by[i, h, v]:
                if size > left:
                    break
                out[k, a, b + x, y, z] += price * pay
    den = (scale * 3**H) << (11 * H)
    return {key: (val + den - 1) // den for key, val in out.items() if val}


def reference(H, table, supply):
    out = Counter()
    for (i, a, b, c, d), price in table.items():
        for j in range(b + 1):
            for u in range(c + 1):
                for v in range(d + 1):
                    h = j + u + v
                    pay = Q(price * factorial(h) * comb(b, j) * comb(c, u) * comb(d, v), 3**v)
                    for (k, fresh, m, e, r), mass in supply[i].items():
                        t = h - r
                        if not 0 <= t <= k + fresh - i:
                            continue
                        state = k, fresh + e, m - e + a, b - j, c + d - u - v
                        if sum(state) <= H:
                            rate = Q(comb(k + fresh - i, t), 512**t)
                            out[state] += pay * mass * rate * factor(t, fresh, r, v)
    return {key: ceil(val) for key, val in out.items() if val}


def suffix(restarts, i, start=8):
    assert start in range(4, 29, 4)
    H = i + 5
    X, L = restarts.U.R.X, restarts.U.R.U.L
    half = partial(X.supply, slotter=partial(L.chosen, u=Q(1, 2)))
    _, initial = next(X.tables(H, 32, half))
    table = {key: ceil(S * w) for key, w in initial.items() if w}
    for b in range(28, start - 1, -4):
        supply = half(H, b)
        updated = roll(H, table, supply)
        if H == 5:
            assert updated == reference(H, table, supply)
        table = updated
    return {key: Q(w, S) for key, w in table.items()}


def ordinary(restarts, index):
    unused, _, late = original_ordinary(restarts, index)
    return unused, (1, Q(1, 1024), Q(1, 1024), Q(1, 2048), Q(1, 2048)), late


original_ordinary = E.ordinary


def site_price(restarts, index, h, release):
    if not release:
        return restarts.first(index, h)
    if release == 1:
        if h < 11:
            return Q(0)
        return Q(1, 2048 if h >= 15 else 1024)
    assert release == 5 and h <= 15
    if h < 15:
        return Q(0)
    return Q(1, 512 if index == 2 else 1024)


@cache
def extra(restarts, i, j, index, e, release):
    shapes = restarts.P.shapes
    weights = [Q(0)] * 5
    for atom in shapes.SHAPES:
        if atom[0] != e or not shapes.eligible_s(i + 4, j, 2, index, atom):
            continue
        a, x = atom[1]
        h = j + 1 + e + a
        mass = site_price(restarts, index, h, release) * shapes.fraction_s(i + 4, j, atom)
        weights[0] += mass
        for lane, low in enumerate((12, 16, 20), 2):
            gap = max(9 + int(x > 0) - a, low - h)
            weights[lane] += mass * Q(1, 1 << min(11, gap))
    return tuple(weights)


def rebook(rows, i, costs):
    word = rows.WORD[i]
    moves = {}
    for key, upper in costs.items():
        booked = rows.read_interior(word, *key)
        if upper > booked:
            assert key in ((4, 1), (4, 2))
            moves[key] = upper - booked
    debt = sum(moves.values())
    moves[6, 0] = -debt
    updated = word + sum(value << (48 * (3 * (j - 1) + k)) for (j, k), value in moves.items())
    total = 0
    for j in range(44):
        for k in range(3):
            after = rows.read_interior(updated, j, k)
            assert after == rows.read_interior(word, j, k) + moves.get((j, k), 0)
            assert after >= costs.get((j, k), 0)
            total += after
    assert total == rows.TICKS[i]
    slack = rows.read_interior(updated, 6, 0) - costs[6, 0]
    print("moves", i, moves.get((4, 1), 0), moves.get((4, 2), 0), slack, flush=True)
    return updated


def report(restarts, i, first, columns, table):
    rows = restarts.P.rows
    costs = {}
    total = excess = 0
    base = Q(0)
    for j, k in restarts.CELLS:
        sums = E.price(restarts, i, j, k, first, columns, table)
        book = rows.read_interior(rows.WORD[i], j, k)
        cost = ceil(E.F.TICKS * sum(sums))
        print(i, j, 16 << k, book, cost, *(ceil(E.F.TICKS * v) for v in sums), flush=True)
        costs[j, k] = cost
        total += book
        excess += max(0, cost - book)
        base += sums[0]
    print("row", i, total, sum(costs.values()), ceil(E.F.TICKS * base), excess, flush=True)
    return rebook(rows, i, costs)


def replay(indices, markers=extra):
    restarts = E.load("three_grid_restarts")
    assert S == restarts.S and len(restarts.CELLS) == 8
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "words")
        restarts.P.M.compile_words(exe)
        with restarts.P.M.processor(exe) as worker:
            first, columns = E.matrices(restarts, worker)
    print("i j w booked upper contributions_by_e")
    print("row i booked upper zero_restart sum_positive_excess")
    print("moves i to_width32 to_width64 remaining_donor_slack")
    with patch.object(E, "ordinary", ordinary), patch.object(E, "extra", markers):
        for i in indices:
            report(restarts, i, first, columns, E.scaled(suffix(restarts, i)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    runs = parser.add_mutually_exclusive_group()
    runs.add_argument("--pilot", action="store_true", help="replay row 6")
    runs.add_argument("--rows", nargs="+", type=int, choices=range(11), help="replay these rows")
    args = parser.parse_args()
    check_gaps()
    check_factors()
    if args.pilot or args.rows:
        replay([6] if args.pilot else args.rows)
