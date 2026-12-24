"""Count the deep cells, check the scalar budget and price the complete terms.

See Uniform2754WorkerThreeDeep.md. Local files only. No side price or
physical hypothesis is inferred from a historical decimal cost.
"""
import argparse
import csv
import hashlib
import io
import json
import re
import sys
import tempfile
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import ceil, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreePrefixFold as fold

T = 2**20
WIDTH = fold.WIDTH
LOADS = {(k, n) for k, top in enumerate((68, 72, 73)) for n in range(29, top + 1)}
TARGET = F("1012.982")
EXPECTED = "79b02c9a1dc2a0bb79724e571ae40157e970fd224f9bdc75c5189dcd5f477aaf"
SOURCES = {
    "src/Alias29Pooled.lean": "30b9032d931284a35256bec4acc1c34699e9532284d31876e579ee630c2c3b88",
    "src/Uniform2754HighSourceBill.lean": "d9542fdf5118997160dbbcca0a49ea8c55acb27e4bf2a88c5d20a558fa818cd6",
    "src/Uniform2754HighSourceTable.lean": "d61edf1e50b191f184219d4b9cbeec74862c0def7035d37e282d5674e78da6e8",
    "src/Uniform2754HighSourceJointLedger.lean": "b67b226d74bd4d93ca90ba11f14a88549830c4b57aa4da285c6b9d71915cf946",
    "src/Uniform2754HighEndpointMarkers.lean": "3895cabf9c5ffd2c92038bda99d5b6b7cad961d2a4695c7a60186c7b71d58212",
    "src/Uniform2754HighSourceOrbitSpare.lean": "aab1fe22ac0eda53ecaa13c828deb92ce470a149d3f5ad6f3c72fb923c088588",
    "src/Uniform2754HighSourceOrbitTrade.lean": "98e625aa66b766f6714551fbc7995e56a17af19c7777c13b17dec2ef48c0238e",
    "data/Uniform2754ChainRepairPhysicalCarrierStopEnd.csv": "b6b1d7ef84161dbc33c3cad7492a85a9bf9fa741987f7557d80a131a9396ee00",
    "data/Uniform2754ChainRepairPhysicalEndDebit.csv": "90481ab65deaec3c818bcea041e3b3dcb7384cf5d8d8207cd2182ec7e57685d3",
    "data/Uniform2754HighEndpointMarkerExact.json": "5f405340dd79e32325b6a225e5513b1c82bb916bdcedd4e69b4b246a5ce16103",
}
digest = fold.digest


@cache
def data(name):
    rel = ("src/" if name.endswith(".lean") else "data/") + name
    b = (ROOT / rel).read_bytes()
    assert digest(b) == SOURCES[rel], name
    return b.decode()


def csv_rows(name):
    return csv.DictReader(io.StringIO(data(name)))


def unique(pairs):
    out = {}
    for key, v in pairs:
        assert key not in out, key
        out[key] = v
    return out


def main_split():
    a = unique(
        ((int(k), int(q)), tuple(map(int, v.split(","))))
        for k, q, v in re.findall(
            r"\| (\d+),(\d+) => ⟨([0-9,]+)⟩", data("Uniform2754HighSourceTable.lean")
        )
    )
    reduced = unique(
        ((int(k), int(q)), int(v))
        for k, q, v in re.findall(
            r"\| (\d+),(\d+) => (\d+)", data("Uniform2754HighSourceJointLedger.lean")
        )
    )
    assert len(reduced) == 55 and reduced.keys() <= LOADS
    assert a.keys() == LOADS | {(2, 77)} and a[2, 77] == (0, 0, 0, 0, 53)
    for i in [0, 1, 2, None]:
        rows = [
            (v[1], reduced.get((k, q), v[1]), *v[2:])
            for (k, q), v in a.items()
            if k == i or i is None
        ]
        c, r, g, p, l = map(sum, zip(*rows))
        print(
            "HighSource",
            i,
            len(rows),
            c,
            r,
            g,
            p,
            l,
            "early",
            r + g + p,
            "total",
            r + g + p + l,
        )
    assert r + g + p + l == 1426764342 and c + g + p + l == 1604494668
    correction = F(28287, 10**6) + F(6528, 2**24)
    assert F(r + g + p + l, T) + correction <= 1361
    print(
        "HighSource correction", correction, "total", F(r + g + p + l, T) + correction
    )

    # These are consequences of the displayed totals, conditional
    # on the branch-specific fits and with their reserve still separate.
    spare = data("Uniform2754HighSourceOrbitSpare.lean")
    trade = data("Uniform2754HighSourceOrbitTrade.lean")
    late_credit = unique(
        ((int(k), int(n)), int(v))
        for k, n, v in re.findall(
            r"\| (\d+),(\d+) => (\d+)",
            spare.split("def lateCredit ")[1].split("def optionRow ")[0],
        )
    )
    assert len(late_credit) == 15 and sum(late_credit.values()) == 33796144
    assert all(v <= a[key][4] for key, v in late_credit.items())
    later = sum(row[4] for row in a.values())
    for name, options, own in (
        ("lateOnly", "false true", spare),
        ("earlyOnly", "true false", spare),
        ("allThree", "true true", spare),
        ("averagedExtra", "false true true", trade),
    ):
        block = own.split("theorem " + name + " ")[1].split("theorem ")[0]
        ticks = int(
            re.search(r"(?:sumTicks|total) " + options + r" = (\d+) by decide", block)[
                1
            ]
        )
        used = later - (sum(late_credit.values()) if options.endswith("true") else 0)
        print(name, "implied early", ticks - used, "late", used, "before reserve")
    return {(k, n): a[k, n][0] for k, n in LOADS}


def group_weights(dest):
    # Already in ticks. Each weight includes Load.unitCap exactly once.
    z1, z3 = 5 * 960 + 6 * 32, 5 * 312 + 6 * 100
    zm = 2**18 * z1 * z3 - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    scale = F(2**81 * 39 * 135 * 255**15 * (2**62 // 255**6) * 4002, 2**129)
    core = data("Alias29Pooled.lean")
    ws = Counter()
    for k in range(3):
        pool = list(
            map(
                int, re.search(r"if k = %d then \[([0-9, ]+)\]" % k, core)[1].split(",")
            )
        )
        pos = (960 * 312, 960 * 100 + 32 * 312, 32 * 100)[k]
        unit = scale * F((745, 820, 828)[k], 29 * zm)
        for i, n in sorted(LOADS):
            if k != i:
                continue
            base = F(pos * 2**18 * pool[n] * 10**6 * T, 2**200) * unit
            fine = (
                n if n <= 37 or n >= 54 else next(v for v in (40, 44, 49, 53) if v >= n)
            )
            for part, e in enumerate((fine, dest[k, n])):
                assert n <= e <= 77
                ws[part, k, e] += base * F(2048, 2045) ** (e - n)
    assert Counter(p for p, _, _ in ws) == {0: 93, 1: 32} and min(ws.values()) > 0
    return ws


def budget(ordered, expenses):
    assert (ordered, expenses) == (6288259, (30860, 4762, 1851151))
    # Conditional input, in ticks. See Deep section 4.
    starts = 221915339 + 5292057 + 26 * len(LOADS)
    gap = 501217897
    early = starts + gap
    assert (early, early + ordered) == (728428647, 734716906)
    fixed = ordered + sum(expenses[:2]) + 993375
    room = floor(T * TARGET) - early - fixed
    assert room == 326442710
    print("B assumed", early, "O", ordered, "delta", 993375, "reserve", expenses)
    print("B + J limit", room + early, "J limit at this B", room)
    return room


def review(ws):
    # The used field selects a label by string equality. No decimal
    # in the three model-cost fields is evaluated or used as a bound.
    cells = {}
    selected = defaultdict(list)
    for r in csv_rows("Uniform2754ChainRepairPhysicalCarrierStopEnd.csv"):
        key = WIDTH.index(int(r["width"])), int(r["q"]), int(r["t"]) - 1
        size = int(r["m"])
        cell = (*key, size)
        assert cell not in cells and r["used"]
        project = r["used"] == r["projected"]
        assert project != (r["used"] == r["ordered"])
        cells[cell] = None if project else int(r["usedTicks"])
        if project:
            selected[key].append(size)
    expected = {
        (k, n, j, s)
        for part, k, n in ws
        for j in (range(26, 32) if part == 0 else range(32, 36))
        for s in range(3, 12 if j < 33 else 7)
    }
    assert len(expected) == 5694 and cells.keys() == expected
    ordered = [t for t in cells.values() if t is not None]
    keys = {
        (k, n, j) for part, k, n in ws for j in (range(26, 32) if part == 0 else [32])
    }
    assert len(keys) == 590 and keys == selected.keys()
    assert len(ordered) == 2433 and sum(map(len, selected.values())) == 3261
    assert min(ordered) > 0
    late = {(k, n, j) for part, k, n in ws if part == 1 for j in range(33, 40)}
    assert len(late) == 224 and not (keys & late)
    plan = sorted(keys, key=lambda x: (x[1], x[2], x[0])) + sorted(late)
    assert 32 * (3 * 5 + 4 * 1) == 608 and 32 * (4 * 8 + 4 * 9) == 2176
    print(
        "Review",
        len(cells),
        "ordered",
        len(ordered),
        "projected",
        len(cells) - len(ordered),
    )
    print("Groups", len(keys), len(late), "partials", sum(j <= 33 for k, n, j in plan))
    reserve = {}
    for r in csv_rows("Uniform2754ChainRepairPhysicalEndDebit.csv"):
        row = int(r["part"]), WIDTH.index(int(r["width"])), int(r["q"])
        assert row not in reserve and ws[row] == T * F(r["weight"]), row
        reserve[row] = tuple(int(r[s]) for s in ("physical", "ordered", "projected"))
    assert reserve.keys() == ws.keys()
    expenses = tuple(map(sum, zip(*reserve.values())))
    return plan, dict(selected), budget(sum(ordered), expenses)


@cache
def markers():
    marker = json.loads(data("Uniform2754HighEndpointMarkerExact.json"))
    lean = re.findall(
        r"\| ([012]) => !\[([0-9, ]+)\]", data("Uniform2754HighEndpointMarkers.lean")
    )
    table = unique((int(c), list(map(int, row.split(",")))) for c, row in lean)
    assert len(table) == 3 and all(len(row) == 78 for row in table.values())
    assert marker == [table[c] for c in range(3)]

    assert all(type(v) is int and v >= 0 for line in marker for v in line)
    return marker


def histogram(height, limit=77):
    """Count complete paths by length and final generation, at cap = height."""
    end = 1 << height
    # Incoming paths of each length, indexed by the last two right endpoints.
    incoming = [defaultdict(Counter) for _ in range(end)]
    incoming[0][-1][0] = 1
    result = defaultdict(Counter)
    for r, buckets in enumerate(incoming):
        for generation in range(height):
            step = 1 << (height - generation - 1)
            x = (r + step) // (2 * step)
            left = max(0, (2 * x - 1) * step)
            right = min(end, (2 * x + 1) * step)
            assert left <= r < right
            for previous, starts in buckets.items():
                if previous >= left:
                    continue
                for d, count in starts.items():
                    if d >= limit:
                        continue
                    if right == end:
                        result[d + 1][generation] += count
                    else:
                        incoming[right][r][d + 1] += count
        buckets.clear()
    return dict(result)


def cross_check(height, by_size, limit=77):
    """Recount by remaining length from explicit tiles, ignoring final generation."""
    end = 1 << height
    intervals = [[] for _ in range(end + 1)]
    for level in range(height):
        half = 1 << level
        for center in range(0, end + 1, 2 * half):
            left, right = max(0, center - half), min(end, center + half)
            for site in range(left, right):
                intervals[site].append((left, right))
    assert all(len(options) == height for options in intervals[:end])

    @cache
    def suffix(l, r, d):
        if d == 0:
            return int(r == end)
        if d > end - r:
            return 0
        return sum(suffix(r, b, d - 1) for a, b in intervals[r] if l < a)

    for d in range(3, limit + 1):
        assert suffix(-1, 0, d) == sum(by_size.get(d, {}).values())
    suffix.cache_clear()
    return limit - 2


@cache
def counts(h):
    rows = histogram(h)
    assert cross_check(h, rows) == 75
    return {d: sum(row.values()) for d, row in rows.items()}


def prepare():
    fold.validate_sources()
    ws = group_weights(main_split())
    plan, mask, room = review(ws)
    markers()
    for h in range(6, 11):
        counts(h)
    print("Verified 234 marker entries, 125 weights and 375 shape counts")
    return ws, plan, mask, room


def complete(ws, key, x, sizes):
    k, n, j = key
    weight = ws[j >= 32, k, n]
    if j <= 34:
        assert 26 <= j <= 34
        entries = markers()
        prices = Counter()
        for c in range(3):
            for d, mass in enumerate(x):
                size = min(11, c + d)
                prices[size] += (
                    mass * entries[c][d] * (2 if size == 11 else 1) / 1024**c
                )
        w = weight * F(2 * n, 2048)
        if j <= 32:
            return sum(ceil(w * prices[s]) for s in sizes)
        return ceil(w * sum(prices[s] for s in range(7, 12)))
    assert 35 <= j <= 39
    h = 45 - j
    b = counts(h)
    w = weight * min(1, F(2 * n, 2**h))
    return ceil(
        w
        * sum(
            x[d] * b.get(d, 0) * (2 if d >= 11 else 1)
            for d in range(7 if j == 35 else 11, n + 1)
        )
    )


def request(key, ws):
    k, n, j = key
    weight = ws[j >= 32, k, n]
    ell = weight.numerator.bit_length() - weight.denominator.bit_length() + 1
    return WIDTH[k], n, j, max(0, min(256, 256 - ell - 16))


def transcripts(plan, ws, source, save):
    # Both a new calculation and the optional cache have to reproduce
    # the complete ordered output, including all discarded mass.
    specs = [request(key, ws) for key in plan]
    if save:
        assert source is None
        save.mkdir(exist_ok=False)

    def name(key):
        return "%d-%d-%d.dat" % key

    with tempfile.TemporaryDirectory() as work:
        if source:
            iterator = ((source / name(key)).read_bytes() for key in plan)
        else:
            program = Path(work) / "prefix"
            fold.compile_program(program)
            iterator = (line.encode() for line in fold.generate(program, specs))
        checksum = hashlib.sha256()
        for i, (key, spec, raw) in enumerate(zip(plan, specs, iterator, strict=True)):
            row, error = fold.inflate(spec, raw.decode())
            checksum.update(raw)
            if save:
                with (save / name(key)).open("xb") as output:
                    output.write(raw)
            if source is None and (i + 1) % 50 == 0:
                print("Folded", i + 1, "of", len(specs), flush=True)
            yield key, row
        assert checksum.hexdigest() == EXPECTED, checksum.hexdigest()
        print("Integer transcripts", len(specs), checksum.hexdigest())


def price_rows(inputs, source, save, partial=None, detail=None):
    ws, plan, mask, room = inputs
    lines = []
    costs = Counter()
    for key, values in transcripts(plan, ws, source, save):
        k, n, j = key
        x = fold.moments(n, values)
        p = complete(ws, key, x, mask.get(key))
        r = 0
        if j <= 33 and partial is not None:
            r = ceil(ws[j >= 32, k, n] * F(2 * n, 2048) * partial(n, j, x))
        lines.append("%d %d %d %d %d\n" % (k, n, j, p, r))
        costs[j, "complete"] += p
        costs[j, "partial"] += r
    for j in range(26, 40):
        print(
            j,
            "complete",
            costs[j, "complete"],
            "partial",
            costs[j, "partial"] if partial else "omitted",
        )
    projected = sum(costs[j, "complete"] for j in range(26, 33))
    other = sum(costs[j, "complete"] for j in range(33, 40))
    assert projected == 17294963 and other == 42265859
    print("Projected", projected, "additional complete", other)
    if partial is not None:
        short = sum(costs[j, "partial"] for j in range(26, 34))
        total = projected + other + short
        print("Partial", short, "sum", total, "remaining for last 2176", room - total)
    raw = "".join(lines).encode()
    print("Price detail hash", digest(raw))
    if detail:
        with detail.open("xb") as f:
            f.write(raw)
    return costs


def row_options(parser):
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--rows", type=Path, help="read a digest-checked folder of 814 transcripts"
    )
    source.add_argument(
        "--save-rows", type=Path, help="write transcripts to a new folder"
    )
    parser.add_argument(
        "--detail", type=Path, help="write per-row price detail to a new file"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--audit-only", action="store_true", help="omit the long prefix calculation"
    )
    row_options(parser)
    args = parser.parse_args()
    if args.audit_only and (args.detail or args.save_rows or args.rows):
        parser.error("row options require the full calculation")
    inputs = prepare()
    if not args.audit_only:
        price_rows(inputs, args.rows, args.save_rows, detail=args.detail)


if __name__ == "__main__":
    main()
