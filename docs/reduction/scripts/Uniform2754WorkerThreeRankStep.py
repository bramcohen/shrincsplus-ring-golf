"""Check the exact cumulative rank inequalities for every legal active roster."""

from collections import Counter
from itertools import accumulate, product
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductEdges as E
import Uniform2754WorkerThreeProductRank as R

PIN = "c8d4922e310e701005fe09f0a6313a51bcb9e606"
SCALE = 1 << 60
SHAPES = (0, 1, 2, 4, 5)
ZERO = (0,) * 17


def bank():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        for suffix in ("CellCommon", "EBankDefs"):
            name = f"src/Uniform2752FinalPProduct{suffix}.lean"
            data = subprocess.check_output(
                ["git", "show", f"{PIN}:{name}"], cwd=R.S.W.ROOT
            )
            (root / name).write_bytes(data)
        return E.unpack(root, "EBankDefs", "sharedRawRankGroup")


def entries(offset, helper, target):
    # Subtract twice the target site before testing either child.
    used = sends = added = 0
    for bit in (3, 2, 1, 0):
        b, c = helper >> bit & 1, target >> bit & 1
        child = (2 * offset + b) % 2049
        other = (2 * offset + 1 - b) % 2049
        added += (child < 2) - (offset == 0)
        if offset and (child < 2 or other == 1 - c):
            used += 1
            if child >= 2:
                sends += 1
        offset = (child - c) % 2049
    return used, sends, added


def check_entries():
    rows = Counter()
    for x, b, c in product(range(2049), range(16), range(16)):
        m, e, a = entries(x, b, c)
        assert 0 <= e <= m <= 1 and m == e + a
        rows[m, e, a] += 1
    assert set(rows) == {(0, 0, 0), (1, 0, 1), (1, 1, 0)}
    # One center and two labelled sends at time 12 on the zero route.
    x = (2**12 + 1027) % 2049
    assert x == 1025
    block = [entries(0, 0, 0)] + [entries(x, 8, 0)] * 2
    m, e, a = map(sum, zip(*block))
    assert (m, m - min(1, e), a) == (2, 1, 0)
    print("Physical blocks", sum(rows.values()), sorted(rows.items()))


def check_bins():
    bins = {}
    for n in sorted({n for _, n in R.S.W.BOOKS}):
        bins[n] = []
        for f in range(n + 1):
            weights = [max(0, (2 * f - n) * 2048)]
            for j in range(1, 12):
                w = 2048 * n // (1 << j)
                weights.append(max(0, min(4096 * f - w, 2 * w - 2048 * f)))
            assert sum(weights) == 2048 * f
            packed = sum(w << (192 * j) for j, w in enumerate(weights))
            assert packed == R.S.split(n, f)
            bins[n].append(packed)
    return bins


def cdf(box, points):
    # Number of four-coordinate offers at or below each corner. Start
    # with a histogram of full words and sum up along each axis.
    values = Counter(points)
    for axis in range(4):
        for x in box:
            if x[axis]:
                prev = x[:axis] + (x[axis] - 1,) + x[axis + 1 :]
                values[x] += values[prev]
    return values


def run_list(start):
    for j in range(5):
        yield "initial", 0, j
    for t in range(start, 4):
        yield "visit", t, t
        yield "send", t, t
        for j in range(t + 1, 5):
            yield "joins", t, j


def events(kind, t, j):
    for n in range(4):
        if kind in ("visit", "send"):
            yield kind if n == t else "silent"
        elif kind == "joins" and n <= t:
            yield "enter" if n == t else "silent"
        else:
            yield "follow" if n < j else "depart" if n == j else "silent"


def atom(kind, t, j, boost):
    if kind == "visit":
        return 0, 0, t, 16
    if kind == "send":
        return t, t + 1, 4, 16 * boost
    lo = 0 if kind == "initial" else t + 1
    copies = 1 << (lo if j == 4 else 3 - j + lo)
    return lo, j, j, copies


def local(run, words, top, box):
    kind, t, j = run
    ev = tuple(events(*run))
    occupied = sum(1 << n for n, e in enumerate(ev) if e in ("follow", "depart"))
    wide = kind == "send"
    final_bit = t + 1 if kind in ("visit", "send") else min(j + 1, 4)
    radius = 2 if wide else 1
    pos = final_bit - 1
    blocks = 1 if pos == 0 or (radius == 2 and pos == 1) else 2
    slot = 2 if ev[3] in ("enter", "follow") else 2 - blocks
    copies = atom(*run, 1)[3]
    lo, hi, visit, _ = atom(*run, 2)

    def offer(word):
        return tuple(
            top[d] if d == visit else word[d] + 1 if lo <= d < hi else 0
            for d in range(4)
        )

    center = kind == "initial"
    assert center or copies % 2 == 0
    units = copies if center else copies // 2
    return (
        4 if center else t,
        occupied,
        slot,
        units << (192 * int(wide)),
        cdf(box, map(offer, words)),
    )


def collapse(atoms, x, mask):
    rows = [[0] * 3 for _ in range(5)]
    for index, occupied, slot, units, counts in atoms:
        if not occupied & mask:
            rows[index][slot] += units * counts[x]
    return tuple(rows[4]), tuple(map(tuple, rows[:4]))


def controls(atoms, top, full, intervals):
    # Shape 4 allows every run. At the top corner every word passes.
    # Mask 2 forbids slot 1 and distinguishes central from merely live.
    rules = (
        ("double send copies", 0),
        ("omit departures", 2),
        ("occupy entry", 2),
        ("omit send shift", 0),
        ("drop final entry survivor", 0),
        ("use short radius on sends", 0),
    )
    for rule, mask in rules:
        bad = []
        for (kind, t, j), (index, bits, slot, units, counts) in zip(run_list(0), atoms):
            if rule == "double send copies" and kind == "send":
                units *= 2
            if rule == "omit departures" and kind in ("initial", "joins") and j < 4:
                bits &= ~(1 << j)
            if rule == "occupy entry" and kind == "joins":
                bits |= 1 << t
            if rule == "omit send shift" and kind == "send":
                units >>= 192
            if rule == "drop final entry survivor" and kind == "joins" and t == 3:
                slot = 0
            if rule == "use short radius on sends" and kind == "send" and t == 1:
                slot = 0
            bad.append((index, bits, slot, units, counts))
        expected = R.S.runs(0, full, intervals, mask)
        assert collapse(atoms, top, mask) == expected
        assert collapse(bad, top, mask) != expected, rule
    print("Incorrect local rules rejected", len(rules))


def factors(shape, bins):
    # Rebuild the inputs to the product using offers of individual words.
    # Use interval counts only to compare the resulting factors.
    book, start = R.L.SHAPES[shape]
    words = list(R.S.W.words(book).elements())
    top = tuple(max(col) + 1 for col in zip(*words))
    box = list(product(*(range(t + 1) for t in top)))
    count = cdf(box, (tuple(v + 1 for v in word) for word in words))
    H = {x: bins[len(words)][count[x]] for x in box}
    shifts = list(product(range(2), repeat=4))
    atoms = [local(run, words, top, box) for run in run_list(start)]
    ordinary, retained = Counter(), Counter()
    windows = iter(R.S.grid(book))
    corners = 0
    for x in box:
        delta = sum(
            (-1) ** sum(e) * H.get(tuple(a + b for a, b in zip(x, e)), 0)
            for e in shifts
        )
        if not delta:
            continue
        corners += 1
        forward, full, intervals = next(windows)
        assert forward == delta and full == tuple(a == b for a, b in zip(x, top))
        if shape == 4 and x == top:
            controls(atoms, top, full, intervals)
        for mask in range(0, 16, 2):
            key = collapse(atoms, x, mask)
            assert key == R.S.runs(start, full, intervals, mask)
            if not mask:
                ordinary[key] += delta
            retained[key] += (-1) ** mask.bit_count() * delta
    assert H[top] > 0 and next(windows, None) is None
    print("Local", shape, "runs", len(atoms), "box", len(box), "corners", corners)
    return ordinary, retained


def groups(shape):
    for k in range(9):
        for m in range(1 if shape == 0 else min(4, 8 - k) + 1):
            yield 0, k, m, (0,)
            if shape >= 4 and m:
                yield 1, k, m, (1,)
                yield 2, k, m, (2, 3, 4, 5)


def exits(k, m):
    for a in range(k + m + 1):
        for b in range(k + m - a + 1):
            yield a, b


def shifts(shape, i):
    # Return the two integer weights and their denominator at the lower shift s.
    if shape or not i:
        return 0, 1, 0, 1
    if i == 1:
        return -4, 1, 0, 1
    s = -(i - 1).bit_length() + 1
    hi = (2 << -s) - i
    assert 0 <= hi < i and (i + hi) == 2 << -s
    return s, i - hi, hi, i


def thresholds(row, m, s, lo, hi):
    # A threshold on the 21 lanes reads at most two of the 17 raw prefixes.
    def at(j):
        return row[max(0, min(16, j))]

    return [lo * at(t - 4 + m - s) + hi * at(t - 5 + m - s) for t in range(21)]


def check(shape, shared, bins):
    inputs = factors(shape, bins)
    raw = [
        dict(R.prefixes(shape, role, *inputs))
        for role in range(6 if shape >= 4 else 1)
    ]
    roster, extra = Counter(), Counter()
    used = {}
    witness = None
    for role, k, m, profiles in groups(shape):
        count = extra if role == 1 and m > 1 else roster
        before = count["edges"]
        count["groups"] += 1
        count["profiles"] += len(profiles)
        for a, b in exits(k, m):
            key = shape, role, k, m, a, b
            i = k + m - a - b
            s, lo, hi, weight = shifts(shape, i)
            den = weight * 2048 * R.L.denominator(shape, k, m)
            rows = []
            for p in profiles:
                row = raw[p].get((k, m, a, b), ZERO)
                assert 0 <= row[0] and all(x <= y for x, y in zip(row, row[1:]))
                assert row[12 + m] == row[-1]
                if not i or not k:
                    assert row[0] == row[-1]
                rows.append(thresholds(row, m, s, lo, hi))
                assert rows[-1][0] == row[0] * weight
                assert rows[-1][-1] == row[-1] * weight
            digits = shared.get(key, (0,) * 21)
            if any(digits):
                used[key] = digits
                count["edges"] += 1
            count["exits"] += 1
            count["tests"] += 21 * len(rows)
            for t, (top, values) in enumerate(zip(accumulate(digits), zip(*rows))):
                delta = top * den - SCALE * max(values)
                assert 0 <= delta < den, (key, t, delta, den)
                if delta:
                    count["strict"] += 1
                gap = top * den - SCALE * min(values)
                if gap >= 2 * den and witness is None:
                    witness = key, t, values.index(min(values)), gap // den
        if count["edges"] > before:
            count["nonempty"] += 1
    assert used == {key: v for key, v in shared.items() if key[0] == shape}
    print("Shape", shape, dict(roster), "extra", dict(extra), flush=True)
    if witness:
        print("Profile gap in grid units, rounded down", witness)
    return roster, extra


def main():
    check_entries()
    bins = check_bins()
    shared = bank()
    assert R.L.SHAPES == ((0, 4), (1, 3), (1, 2), (1, 1), (2, 0), (3, 0))
    assert R.S.ROLES[:2] == ((1, 1, 1, 1), (2, 1, 1, 1))
    for d, row in enumerate(R.S.ROLES[2:]):
        assert row == tuple(0 if t < d else max(1, 4 >> (t - d)) for t in range(4))
    total, extended = Counter(), Counter()
    for shape in SHAPES:
        counts, extra = check(shape, shared, bins)
        total.update(counts)
        extended.update(counts + extra)
    assert total["groups"] == 217 and total["tests"] == 181713
    assert extended["groups"] == 253 and extended["edges"] == len(shared) == 5138
    print("Roster", dict(total))
    print("All", dict(extended), R.L.digest(shared))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    main()
