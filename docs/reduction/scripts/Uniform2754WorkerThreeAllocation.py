"""Check the two early-row allocations and finite steps in the paper comparison."""

import argparse
import importlib.util
import re
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path


DOC = Path(__file__).resolve().parents[1]
STEM = "Uniform2754WorkerThree"
EARLY = {(j, 16 << k) for j in (4, 5, 6) for k in range(3) if j + k >= 5}
ROWS = range(11)


def check_dates():
    def first(cut, s, lane):
        for d in range(s - 4, cut - 1, -4):
            lane = 1 if d == 32 and lane == 1 else min(3, lane + 1)
        return cut + 4 * lane

    cases = 0
    for b in (8, 12, 20, 24):
        assert first(b, 36, 1) <= 36
        for s in range(b, 36, 4):
            assert first(b, s, 0) <= s
            for slot, grade in product(range(4), range(8)):
                lane = int(grade > 0 and slot + 1 + grade >= 4)
                low = first(b, s, lane)
                for a in range(grade, grade + 1 + int(grade > 0)):
                    i = s + slot
                    assert max(b, low - 4) <= i and low <= i + 1 + a <= 44
                    cases += 1
    print("first mark dates", cases)


def named_product(histogram, shapes, aligned):
    total = sum(histogram.values())
    result = Counter()
    for profile, count in histogram.items():
        for roles in shapes:
            weight = 2 if aligned and roles[2] == 4 else 1
            for lanes in product(range(4), repeat=3):
                key = tuple(lanes.count(l) for l in (1, 2, 3))
                factors = [profile[l-1][r] for l, r in zip(lanes, roles) if l]
                result[key] += Q(count * weight * prod(factors), total * 2048**len(factors))
    return result


def check_heads():
    path = DOC / "scripts" / (STEM + "Restarts.py")
    spec = importlib.util.spec_from_file_location("early", path)
    early = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(early)
    f = early.F
    aligned = Counter(f.profile(y) for y in range(4096))
    assert named_product(aligned, f.SHAPES, True) == f.named()
    for j in (4, 5, 6):
        delta = 7 - j
        heads = [Counter() for _ in range(1 << delta)]
        for head, rest in product(range(1 << delta), range(1 << (12 - delta))):
            y = (head << (12 - delta)) + rest
            lanes = []
            for shift in (0, 4, 8):
                start = delta + shift
                rates = [f.hits(y >> (12 - h), h, start) for h in range(start + 4, 13)]
                lanes.append(tuple(max([1] + [v[r] for v in rates]) for r in range(5)))
            heads[head][tuple(lanes)] += 1
        assert all(sum(h.values()) == 1 << (12 - delta) for h in heads)
        for send in (0, 1):
            half = sum((h for k, h in enumerate(heads) if k >> (delta - 1) == send), Counter())
            assert sum(half.values()) == 2048
            for k in range(3):
                if j + k < 5:
                    continue
                names = named_product(half, f.SHAPES[2:], False)
                if j + k >= 6:
                    names.update(named_product(half, f.SHAPES[:1], False))
                    names.update(named_product(sum(heads, Counter()), f.SHAPES[1:2], False))
                assert names == early.named(j, k, send)
    print("common target products", 1 + 2 * len(EARLY), "with 20 coefficients each")


def check_pairing():
    def after_pairing(h):
        return 0 if h < 9 else 2 if h < 11 else 1

    for start, expected in ((-3, [0] * 5), (-7, [0, 0, 0, 2, 2]),
                            (-11, [2, 2, 2, 2, 1]), (-15, [1] * 5)):
        assert [max(after_pairing(v - u) for u in range(start, start + 4))
                for v in range(-1, 4)] == expected
    q = Q(19, 20)
    worst = 0
    for n in range(4, 15):
        for k in range(1, n + 1):
            assert (1 << k) * 2**k == 4**k
            for aliases in range(n - k + 1):
                pairs = aliases * (n - k - aliases)
                ratio = (Q(pairs, 128) + Q(n*n, 128*256)) / q**2
                assert ratio < 1 - Q(1, 2**k)
                worst = max(worst, ratio)
    assert worst == Q(2737, 8192) / q**2
    print("slot vectors", 4, "failed all-send ratio at most", worst)


def bookings():
    src = DOC.parents[1] / "src" / "Uniform2754ChainThreeInvoice.lean"
    source = src.read_text()
    words = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+",
             source.split("def tripleWord ", 1)[1].split("def tripleTicks ", 1)[0])]
    values = source.split("def tripleTicks ", 1)[1].split("[", 1)[1].split("]", 1)[0]
    totals = [int(x) for x in values.split(",")]
    assert len(words) == len(totals) == 25
    out = {}
    for i, word in enumerate(words):
        row = {(j, 16 << k): word >> (48 * (3*(j-1) + k)) & ((1 << 48) - 1)
               if 1 <= j <= 27 else 0 for j in range(44) for k in range(3)}
        assert sum(row.values()) == totals[i]
        out[i] = row
    return out


def read_table(name):
    result = {}
    for line in (DOC / (STEM + name + ".md")).read_text().splitlines():
        if re.match(r"^\| \d+ \|", line):
            i, *rest = map(int, line.replace(",", "").strip("|").split("|"))
            assert i not in result
            result[i] = rest
    assert set(result) == set(ROWS)
    return result


def compare_tables(book):
    before, after = read_table("Restarts"), read_table("UnitReturn")
    first = read_table("FirstUse")
    comparison = read_table("Allocation")
    for i in ROWS:
        total, upper, _, _ = before[i]
        total2, cost, x, y, slack = after[i]
        assert total == total2 == sum(book[i][cell] for cell in EARLY)
        assert 0 < cost <= upper and cost <= total
        assert min(x, y, slack) >= 0 and x + y + slack < book[i][6, 16]
        b, p, sharp, saved = first[i]
        assert 0 < sharp <= p <= b == book[i][11, 16] and b-p == saved
        old, new, later, full_old, full_new = comparison[i]
        assert (old, new) == (total-upper, total-cost)
        assert later >= saved and full_old == old + later >= 0
        assert full_new == new + later == full_old + upper - cost
    print("published rows", len(ROWS), "original packed entries", sum(map(len, book.values())))
    return before, after, first, comparison


def unique(table, key, value):
    assert key not in table, ("duplicate", key)
    table[key] = value


def compare_replays(book, reports, unit, allocated):
    before, after, first, comparison = reports
    short, large, moves, balances = {}, {}, {}, {}
    totals, base_parts = {}, Counter()
    for line in unit.read_text().splitlines():
        a = line.split()
        if not a or a[0] in ("release", "return", "i") or a[:2] in (["moves", "i"], ["row", "i"]):
            continue
        if a[0] == "row":
            i, b, p, base, excess = map(int, a[1:])
            unique(totals, i, (b, p, base, excess))
        elif a[0] == "moves":
            i, x, y, slack = map(int, a[1:])
            unique(moves, i, [x, y, slack])
        else:
            i, j, w, b, p, *parts = map(int, a)
            assert len(parts) == 8 - j and min(parts) >= 0 and 0 <= sum(parts) - p < len(parts)
            base_parts[i] += parts[0]
            unique(short, (i, j, w), (b, p))
    for line in allocated.read_text().splitlines():
        a = line.split()
        if not a or a[0] == "row":
            continue
        if a[0] == "covered":
            i, left = map(int, a[1:])
            unique(balances, i, left)
        else:
            i, j, w, b, p, grant = map(int, a)
            unique(large, (i, j, w), (b, p, grant))
    assert set(totals) == set(moves) == set(balances) == set(ROWS)
    assert set(short) == {(i, *key) for i in ROWS for key in EARLY}
    late = {(i, 11, 16) for i in ROWS} | {(i, 19, 16) for i in range(7, 11)}
    late |= {(i, 23, 16) for i in (9, 10)}
    assert set(large) == set(short) | late
    improved = changed = needs = 0
    for i in ROWS:
        x, y, slack = moves[i]
        assert moves[i] == after[i][2:]
        b0, p0, base0, excess = totals[i]
        assert [b0, p0] == after[i][:2] and excess == x + y
        assert 0 < base0 <= p0 and 0 <= base_parts[i] - base0 < len(EARLY)
        assert balances[i] == comparison[i][3]
        delta = {(4, 32): x, (4, 64): y, (6, 16): -x-y}
        same, other = {}, {}
        old = new = saved = 0
        for (j, w), base in book[i].items():
            key = i, j, w
            same[j, w] = base + delta.get((j, w), 0)
            other[j, w] = base
            if key not in large:
                assert same[j, w] == base
                continue
            b, charge, grant = large[key]
            assert b == base and 0 < charge <= grant < 1 << 48
            assert grant == charge + (balances[i] if j == 11 else 0)
            other[j, w] = grant
            if key in late:
                assert charge <= b and same[j, w] == b
                if j == 11:
                    assert charge == first[i][1]
                saved += b - charge
                continue
            original, cost = short[key]
            assert b == original and 0 < cost <= charge
            assert cost <= same[j, w] < 1 << 48
            if j == 4:
                assert same[j, w] == max(b, cost)
            if (j, w) == (6, 16):
                assert same[j, w] - cost == slack
            assert (cost == charge) == (i == 0 and w == 64 and j in (4, 5))
            improved += cost < charge
            needs += cost > b
            old += charge
            new += cost
        assert (old, new, saved) == (before[i][1], after[i][1], comparison[i][2])
        assert sum(same.values()) == sum(other.values()) == sum(book[i].values())
        changed += sum(v != book[i][cell] for cell, v in same.items())
    assert (improved, needs, changed) == (86, 10, 16)
    print("cells", len(short), len(large), "lower", improved, "ties", len(short) - improved)
    print("recipients", needs, "changed including donors", changed)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", type=Path, nargs=2, metavar=("UNIT", "ALLOCATION"))
    args = parser.parse_args()
    check_dates()
    check_heads()
    check_pairing()
    original = bookings()
    tables = compare_tables(original)
    if args.compare:
        compare_replays(original, tables, *args.compare)
