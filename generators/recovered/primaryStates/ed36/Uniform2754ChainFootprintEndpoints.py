"""Independent integer checks of all staged CompactJob endpoints. Python 3.11+.

Uses Git objects at the published snapshot. Reads all input in memory and never
writes modules. No build or production calculator is invoked.
"""
import ast
import io
import json
import re
import subprocess
import tarfile
from collections import Counter
from functools import cache, lru_cache
from hashlib import sha256
from itertools import accumulate
from operator import itemgetter
from pathlib import Path
from typing import NamedTuple

import Uniform2754ChainFootprintCaps as caps
import Uniform2754ChainFootprintForecast as forecast
import Uniform2754ChainFootprintJobs as jobs

SNAPSHOT = "28c280b674f319107399d85c7b6152ecaa5c434a"
DATA = "Uniform2754ChainRepairCompactPlans.jsonl"
PLAN = re.compile(r"^def plan([01]) : Plan := \u27e8(.+)\u27e9$", re.M)
UNIT = 1 << 80
BASE = 1 << 448
CYCLE = 2049


class Plan(NamedTuple):
    low: int
    high: int
    g: int
    step: int
    width: int
    offset: int
    extra: int
    last: int
    rates: tuple[tuple[int, int], ...]
    price: int


def sources():
    archive = subprocess.check_output(
        ["git", "archive", "--format=tar", SNAPSHOT, "--", DATA, caps.PREFIX + "*K16*.lean"],
        cwd=Path(__file__).resolve().parent,
    )
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        files = {m.name: tar.extractfile(m).read() for m in tar if m.isfile()}
    data = files.pop(DATA)
    assert sha256(data).hexdigest() == forecast.PLANS_SHA256
    staged = {}
    for line in data.splitlines():
        entry = json.loads(line)
        name = entry["name"].removesuffix(".lean")
        assert caps.BASE.fullmatch(name) and name not in staged
        staged[name] = entry["source"]
    published = {n.removesuffix(".lean"): body.decode() for n, body in files.items()}
    assert len(staged) == 116 and len(published) == 185
    return staged, published


def recovered(staged, published):
    """Do the numerical work on the text recovered from both S9 substitutions."""
    original = {name: body for name, _, body in forecast.forecast(staged)}
    assert len(original) == 1064
    assert all(original[name] == text for name, text in published.items())
    encoded = caps.overlay(staged)
    encoded.pop(caps.HELPER)
    output = jobs.overlay({**original, **encoded})
    output.pop(jobs.HELPER)
    assert output.keys() == original.keys()
    for name, body in output.items():
        if name in staged:
            assert body.startswith(jobs.HEADER)
            raw = caps.reconstruct(caps.HEADER + body[len(jobs.HEADER):])
        else:
            raw = jobs.restore(body)
        assert raw == original[name], name
        yield name, raw


def parameters(text):
    for plan, word in zip(PLAN.finditer(text), caps.FIELD.finditer(text), strict=True):
        assert plan[1] == word[2]
        low, high, g, step, width, offset, extra, last, rates, price = ast.literal_eval(plan[2])
        p = Plan(low, high, g, step, width, offset, extra, last, tuple(rates), price)
        assert 0 <= low <= high <= 57 and width in (8, 16)
        assert 0 < step and 0 <= extra and step + extra <= CYCLE
        assert 0 <= offset and offset + extra + last + 2048 <= 8196
        assert 1 <= len(rates) <= 11 and 0 < last < 2048 and price > 0
        yield int(plan[1]), p, int(word[3], 16)


@lru_cache(22)
def bank(u, g, rates):
    """Evaluate each rate level by interval sums on the circle, one slot at a time."""
    totals = [0] * CYCLE
    for level, (full, edge) in enumerate(rates):
        f = 1 << level
        n, span = g * f, u * f
        assert f <= 1024 and 1 <= n <= 2048
        assert 0 <= min(full, edge) and max(full, edge) <= 1 << 94
        if span >= CYCLE:
            amount = ((n - 1) * full + 2 * edge + 2047) // 2048
            totals = [v + amount for v in totals]
        else:
            circle = [edge] + [full] * (n - 1) + [edge] + [0] * (2048 - n)
            prefix = list(accumulate(circle + circle[:span], initial=0))
            for i in range(CYCLE):
                a = (i * f - 1024) % CYCLE
                totals[i] += (prefix[a + span] - prefix[a] + span - 1) // span
    assert max(totals) < 1 << 127
    return totals


@cache
def factor(price, s, u):
    if u == 2:
        k = (s - 1) // 2
        d = min(k, 1024 - k)
        if d < 512:
            den = max(24, 4 << (d.bit_length() - 1) if d else 2)
            return ((price * den + 1000) * UNIT + 1000 * den - 1) // (1000 * den)
    if u > 2 and u == 2 * s and s < 24:
        return (24 * price * UNIT + 1000 * s - 1) // (1000 * s)
    return (price * UNIT + 999) // 1000


@lru_cache(3)
def geometry(low, high, width, last):
    """Address previous endpoints by their columns. Check against reverse fetch."""
    left, offset = [0], [0]
    count = 1
    output = []
    for s in range(1, last + 1):
        u = 2 * (s & -s)
        x, y = max(0, s - u - high), max(0, s - u - low)
        left.append(x)
        offset.append(count - x // width)
        first = (x + width - 1) // width
        jump = (y + width - 1) // width - first
        assert 0 <= jump < 16 and 0 <= x < s and u <= 2048
        dest = (first + jump) * width
        groups, indices = [], []
        for a in range(x, s):
            col = min(a, dest)
            shift = max(0, (a + width - 1) // width - first - jump)
            if a:
                end = offset[a] + (a - 1) // width
                if col > left[a]:
                    at = offset[a] + (col - 1) // width
                    assert end - shift == at
                    indices.append(at)
                else:
                    # A fetch past the row returns zero.
                    assert end - shift < offset[a] + left[a] // width
            else:
                assert shift == 0
                indices.append(0)
            if a + 1 == s or (a + 1) % width == 0:
                if len(indices) >= 2:
                    groups.append(itemgetter(*indices))
                else:
                    groups.append(indices[0] if indices else None)
                indices = []
                count += 1
        assert not indices and count == offset[s] + (s - 1) // width + 1
        output.append((s, u, tuple(groups)))
    return output


def compress(x):
    """Seven significant bits, rounding upward, with a nine-bit shift."""
    assert x > 0
    exponent = max(0, x.bit_length() - 7)
    mantissa = ((x - 1) >> exponent) + 1
    if mantissa == 128:
        exponent += 1
        mantissa = 64
    assert exponent < 512
    return (mantissa << 9) | exponent


def replay(p, word):
    """One scalar calculation per active lane, with no intermediate cap rounding."""
    rows = [(s, u, bank(u, p.g, p.rates), factor(p.price, s, u), cells)
            for s, u, cells in geometry(p.low, p.high, p.width, p.last)]
    top_fee = top_sum = top_tail = tails = 0
    exact, bounds = [BASE], [BASE]
    for start in range(0, p.last, p.step):
        stop = min(p.last, start + p.step)
        table = [BASE]
        for s, u, rates, fixed, cells in rows[:stop]:
            i = (s - u - stop - p.offset - p.extra) % CYCLE
            j = i + stop - start + p.extra
            top = max(rates[i:j]) if j <= CYCLE else max(max(rates[i:]), max(rates[:j - CYCLE]))
            fee = (fixed * (UNIT + top) + UNIT - 1) >> 80
            if fee > top_fee:
                top_fee = fee
            subtotal = 0
            for address in cells:
                if type(address) is int:
                    subtotal += table[address]
                elif address is not None:
                    subtotal = sum(address(table), subtotal)
                table.append((subtotal * fee + UNIT - 1) >> 80)
            # Prefixes are nonnegative and the row has a final flush.
            if subtotal > top_sum:
                top_sum = subtotal
            if s > start:
                value = table[-1]
                field = (word >> (16 * (p.last - s))) & 65535
                cap = (field // 512) << (field % 512)
                assert value <= cap and field == compress(value), s
                assert cap * 64 <= value * 65
                exact.append(value)
                bounds.append(cap)
        # The packed recurrence checks subtotals BEFORE multiplication even
        # on rows after this lane's stop. The fees are zero there.
        piece_end = min(p.last, (start // (16 * p.step) + 1) * 16 * p.step)
        tails += piece_end - stop
        for _, _, _, _, cells in rows[stop:piece_end]:
            subtotal = 0
            for address in cells:
                if type(address) is int:
                    subtotal += table[address]
                elif address is not None:
                    subtotal = sum(address(table), subtotal)
                table.append(0)
            top_tail = max(top_tail, subtotal)
            assert subtotal < 1 << 484
    assert word >> (16 * p.last) == 0 and len(exact) == p.last + 1
    assert top_fee < 1 << 84 and top_sum < 1 << 484
    return exact, bounds, top_fee, top_sum, tails, top_tail


def dot(a, b, n):
    return sum(x * y for x, y in zip(a[:n + 1], reversed(b[:n + 1]), strict=True))


def audit():
    staged, published = sources()
    all_text = dict(recovered(staged, published))
    counts = Counter()
    used = set()
    digest = sha256()
    heights = [(0, 0, 0)] * 3
    tail_rows = 0
    worst_field = worst_product = (0, 0, 0, 0)

    def note(name, kind, n=1):
        counts[kind] += n
        if name in published:
            counts["published " + kind] += n

    for job, (lo, hi, step) in enumerate(forecast.schedule()):
        name = f"{caps.PREFIX}{job}K16"
        used.add(name)
        note(name, "plans")
        sides = []
        for side, p, word in parameters(all_text[name]):
            assert p.step == step and p.last == 2048 - lo and side == len(sides)
            note(name, "sides")
            note(name, "fields", p.last)
            exact, bounds, fee, subtotal, tails, tail_peak = replay(p, word)
            tail_rows += tails
            for k, v in enumerate((fee, subtotal, tail_peak)):
                heights[k] = max(heights[k], (v, job, side))
            for s in range(1, p.last + 1):
                digest.update(exact[s].to_bytes(64, "big"))
                excess = (bounds[s] - exact[s]) * 10**9 // exact[s]
                worst_field = max(worst_field, (excess, job, side, s))
            sides.append((exact, bounds))
            for first in range(0, p.last, 16 * p.step):
                base = first // p.step
                mod = f"{name}S{side}B{base}"
                used.add(mod)
                check = jobs.SOURCE.search(all_text[mod])
                goal = f"piece plan{side} 16 {base} caps{side} = true"
                assert check.groups() == (f"part{side}_{base}", goal)
                note(mod, "pieces")
        assert len(sides) == 1 + int(7 <= lo <= 9)
        for load in range(lo, hi + 1):
            n = 2048 - load
            exact = dot(sides[0][0], sides[-1][0], n)
            bound = dot(sides[0][1], sides[-1][1], n)
            assert 0 < exact <= bound and bound * 64**2 <= exact * 65**2
            mod = f"{name}P{load}"
            used.add(mod)
            check = jobs.SOURCE.search(all_text[mod])
            goal = f"product {2048-lo} 16 caps0 caps{len(sides)-1} {n} {n+1} = {bound:#x}"
            assert check.groups() == (f"dot{load}", goal)
            note(mod, "products")
            worst_product = max(worst_product, ((bound - exact) * 10**9 // exact, job, load, n))
    assert used == all_text.keys()
    assert counts == {"plans": 116, "sides": 152, "fields": 309076, "pieces": 680, "products": 268,
                      "published plans": 21, "published sides": 24, "published fields": 48669,
                      "published pieces": 104, "published products": 60}
    assert digest.hexdigest() == "c961647138f86bdcf5c65d848fb7bd644ef106edca91828d712810c11c32dff9"
    print("All staged calculations and published subset", dict(counts))
    print("Additional rows past the lane stop", tail_rows)
    for label, bits, (value, job, side) in zip(("Fee", "Subtotal", "Tail"), (84, 484, 484),
                                               heights, strict=True):
        print(label, "maximum ppm of guard", value * 10**6 >> bits, "job", job, "side", side)
    print("Largest endpoint excess in ppb, job, side, position", worst_field)
    print("Largest product excess in ppb, job, load, degree", worst_product)
    print("SHA-256 of scalar endpoints", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the audit assertions execute.")
    audit()
