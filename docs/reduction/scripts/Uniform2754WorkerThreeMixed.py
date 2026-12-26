"""Recompute avoidance polynomials at fixed target words with exact integers.

Use --sample for two small checks, --output DIR for fresh 80-bit enclosures
or --bounds ORDINARY SEND ENTRY to verify all three tables by cross products.
"""

import argparse
import json
import re
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path

ALPHABET = Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean"
CLASSES = {0: ("top", 255), 1: ("second", 255), 2: ("middle", 1445), 8: ("last", 2025)}
LIMIT = 28
BASE = ("ordinary", -1)


@cache
def losses(cls):
    """Count all helper words losing strictly on a subset of days, with one target fixed."""
    name, size = CLASSES[cls]
    text = ALPHABET.read_text(encoding="utf-8")
    raw = int(re.search(rf"def {name} : Nat := (0x[\da-fA-F]+)", text)[1], 16)
    assert raw.bit_length() <= 16 * size
    digits = [tuple((raw >> (16 * i + 4 * d)) & 15 for d in range(4)) for i in range(size)]
    smaller = [{x: sum(1 << i for i, u in enumerate(digits) if u[d] < x)
                for x in range(16)} for d in range(4)]
    result = Counter()
    for word in digits:
        avoid = [(1 << size) - 1]
        for d, x in enumerate(word):
            avoid += [subset & smaller[d][x] for subset in avoid]
        result[tuple(v.bit_count() for v in avoid)] += 1
    assert sum(result.values()) == size
    return result


@cache
def paths(active, phase, mask, start):
    """Count transition histories, leaving the helper's rank tests for one joint lookup."""
    states = {(start, 0): 1}
    for d, rate in enumerate(active):
        bit = 1 << d
        out = Counter()
        for (center, tests), count in states.items():
            if center:
                if not mask & bit:
                    out[False, tests] += count * 1024
                out[True, tests | (mask & bit)] += count * 1024
            else:
                hit = 0 if phase == d or not mask & bit else 2 * rate
                out[False, tests] += count * (2048 - hit - rate)
                out[True, tests] += count * rate
        states = out
    return tuple(tuple((s, n) for (end, s), n in states.items() if end == c and n) for c in (0, 1))


def helper(row, loss):
    return tuple(sum(count * loss[t] for t, count in part) for part in row)


def entrant(e, mask, loss):
    """A synthetic center is present from e to its first departure. Denominator 16 R."""
    silent = 0
    tests = 0
    for d in range(e, 4):
        if not mask & (1 << d):
            silent += (8 >> (d - e)) * loss[tests]
        tests |= mask & (1 << d)
    return silent, (1 << e) * loss[tests]


def tags(cls, active, phase, mask):
    """The ordinary row, the send rows with the send day selected, and the entry rows."""
    yield BASE
    if phase is None and cls == 0:
        return
    first = 0 if phase is None else phase + 1
    for d in range(first, 4):
        if mask & (1 << d):
            yield "send", d
    for e in range(first + 1, 4):
        if phase == 0 and sum(active) == 1:
            continue
        yield "enter", e


def factors(cls, active, phase, mask, modes):
    """Group only identical helper factors. Keep a separate weighted sum for each marker."""
    on, off = (paths(active, phase, mask, c) for c in (True, False))
    table = defaultdict(Counter)
    for loss, count in losses(cls).items():
        key = (*helper(on, loss), *helper(off, loss))
        w = table[key]
        for mode, day in modes:
            if mode == "enter":
                a, b = entrant(day, mask, loss)
            elif mode == "send":
                a, b = loss[1 << day], 0
            else:
                a, b = 1, 0
            w[mode, day, 0] += count * a
            w[mode, day, 1] += count * b
    return table


def shapes(phase):
    for c in range(LIMIT + 1):
        if c < 16:
            for a in range(LIMIT + 1 - c):
                yield c, a
        elif phase is None:
            yield c, 0


def polynomial_rows(cls, active, phase, mask):
    """Exact coefficients in an integer radix larger than any row's total mass."""
    size = CLASSES[cls][1]
    den = (2048**4) * size
    stride = (16 * size**2 * den**LIMIT).bit_length() + 1
    digit = (1 << stride) - 1
    modes = tuple(tags(cls, active, phase, mask))
    slots = list(shapes(phase))
    sums = [[0] * len(slots) for _ in modes]
    for (a, b, x, y), weights in factors(cls, active, phase, mask, modes).items():
        assert a + b <= den and x + y <= den
        scales = [(row, weights[tag + (0,)], weights[tag + (1,)])
                  for row, tag in zip(sums, modes, strict=True)
                  if weights[tag + (0,)] or weights[tag + (1,)]]
        centers = 1
        for i, (c, away) in enumerate(slots):
            if away == 0:
                if c:
                    centers = a * centers + ((b * centers) << stride)
                poly = centers
            else:
                poly = x * poly + ((y * poly) << stride)
            for row, const, slope in scales:
                row[i] += const * poly
                if slope:
                    row[i] += (slope * poly) << stride

    for tag, row in zip(modes, sums, strict=True):
        unit = size * {"ordinary": 1, "send": size, "enter": 16 * size}[tag[0]]
        for (c, away), packed in zip(slots, row, strict=True):
            divisor = unit * den ** (c + away)
            low = [(packed >> (stride * j)) & digit for j in range(17)]
            # At z=1 the sum above degree 16 is less than the radix minus one.
            high = (packed >> (stride * 17)) % digit
            assert sum(low) + high <= divisor < digit
            if tag == BASE and mask == 0:
                assert sum(low) + high == divisor
            yield tag, (c, away), low + [high], divisor


def examples():
    # The send weight is computed at the same target as every helper.
    key = 2, (1, 1, 1, 1), None, 1
    row, = [(v, den) for tag, pair, v, den in polynomial_rows(*key)
            if tag == ("send", 0) and pair == (0, 0)]
    values, den = row
    assert den == 1445**2 and values == [910119] + [0] * 17
    print("middle send", values[0], "/", den)

    # Fifteen centers, one away helper and the entrant can all finish centered.
    key = 1, (0, 0, 0, 1), None, 0
    row, = [(v, den) for tag, pair, v, den in polynomial_rows(*key)
            if tag == ("enter", 1) and pair == (15, 1)]
    values, den = row
    assert values[17] * 16384**16 == den * 1031**15
    assert sum(values) == den
    scaled = values[17] << 80
    print("degree 17 at scale 2^80", scaled // den, (scaled + den - 1) // den)


def specs():
    for cls, counts in ((0, (0,)), (1, (1, 2, 3)), (2, (4,)), (8, (4,))):
        for count in counts:
            active = (0,) * (4 - count) + (1,) * count
            for phase in ((None,) if cls == 8 else (None, 0, 1, 2, 3)):
                for mask in range(16):
                    if phase is None or mask & (1 << phase):
                        yield cls, active, phase, mask


def bounds(path, mode):
    result = {}
    for key, rows in json.loads(path.read_text(encoding="utf-8")):
        cls, active, phase, mask, *day = key
        k = cls, tuple(active), phase, mask, (mode, day[0] if day else -1)
        assert k not in result and len(day) == int(mode != "ordinary")
        table = result[k] = {}
        for c, a, lo, hi in rows:
            assert (c, a) not in table and len(lo) == len(hi) == 18
            table[c, a] = list(zip(lo, hi, strict=True))
    return result


def audit(paths, output):
    if output is not None:
        output.mkdir()
    exported = defaultdict(list)
    tables = {}
    if paths:
        for path, mode in zip(paths, ("ordinary", "send", "enter"), strict=True):
            tables.update(bounds(path, mode))
    blocks, rows = Counter(), Counter()
    digest = sha256()
    for index, key in enumerate(specs(), 1):
        packed_rows = defaultdict(list)
        touched = set()
        for tag, slots, values, den in polynomial_rows(*key):
            k = (*key, tag)
            if tag not in touched:
                blocks[tag[0]] += 1
                touched.add(tag)
            rows[tag[0]] += 1
            if paths:
                checks = tables[k].pop(slots)
                for j, ((lo, hi), val) in enumerate(zip(checks, values, strict=True)):
                    assert type(lo) is int and type(hi) is int
                    assert 0 <= lo * den <= val << 80 <= hi * den, (k, slots, j, lo, hi, val, den)
            if output is not None:
                low = [(v << 80) // den for v in values]
                high = [((v << 80) + den - 1) // den for v in values]
                packed_rows[tag].append([*slots, low, high])
            digest.update(repr((k, slots)).encode("ascii"))
            for val in [den, *values]:
                digest.update(val.to_bytes(200, "little"))
        if paths:
            for mode in touched:
                assert not tables.pop((*key, mode))
        for (mode, day), values in packed_rows.items():
            output_key = [*key] if day < 0 else [*key, day]
            exported[mode].append([output_key, values])
        if index % 16 == 0:
            print("through", index, "masks,", sum(rows.values()), "rows", flush=True)
    assert not tables
    assert blocks == {"ordinary": 256, "send": 280, "enter": 344}
    assert rows == {"ordinary": 89312, "send": 98400, "enter": 121456}
    print("mask tables", dict(blocks), "polynomial rows", dict(rows))
    print("coefficients", 18 * sum(rows.values()), "intervals checked", bool(paths))
    print("sha256", digest.hexdigest())
    for name, result in exported.items():
        with (output / (name + ".json")).open("x", encoding="utf-8") as dest:
            json.dump(result, dest, separators=(",", ":"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bounds", type=Path, nargs=3, metavar=("ORDINARY", "SEND", "ENTRY"))
    parser.add_argument("--output", type=Path, help="write tight 80-bit intervals in a new directory")
    parser.add_argument("--sample", action="store_true", help="check only two boundary examples")
    args = parser.parse_args()
    if args.sample and (args.bounds or args.output):
        parser.error("--sample cannot check or generate a full table")
    examples()
    if not args.sample:
        audit(args.bounds, args.output)
