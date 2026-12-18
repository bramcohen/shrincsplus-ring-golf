"""Small independent checks on the grouped terminal projection. Python 3.11+.

Read the requested versions from local Git objects. No build, network, production
replay or third-party packages. All arithmetic is integral except CSV addition.
"""
import ast
import csv
import json
import re
import subprocess
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from functools import cache
from itertools import product
from math import comb, perm
from pathlib import Path
from types import SimpleNamespace

BASE = "c2668fbef0d4fbe27de56bf8479fea681417e794"
TABLES = "8fd1ec3270d15f2bb9dcadd474f4aab1dabb9da9"
HERE = Path(__file__).resolve().parent
TRADE = "uniform2754/hybrid-work/leader/record2756/trade2755/"


@cache
def source(name, rev=BASE):
    return subprocess.check_output(
        ["git", "show", f"{rev}:{TRADE}{name}"], cwd=HERE
    ).decode("utf-8")


def arithmetic(name, fn, **scope):
    # Only load the named short arithmetic function from the pinned version.
    # This avoids importing the production simulation and its dependencies.
    defs = ast.parse(source(name)).body
    node, = [d for d in defs if isinstance(d, ast.FunctionDef) and d.name == fn]
    scope.update(defaultdict=defaultdict, cache=cache, __builtins__={
        "min": min, "max": max, "range": range, "len": len, "dict": dict, "int": int,
        "list": list, "enumerate": enumerate,
    })
    exec(compile(ast.Module([node], type_ignores=[]), name, "exec"), scope)
    return scope[fn]


def bits(x):
    return {i for i in range(4) if x >> i & 1}


def mask(xs):
    return sum(1 << i for i in xs)


def partition():
    # Incoming requires that a duty has been seen. Generate the flags by
    # their updates, without imposing any extra physical reachability filter.
    flags = {(False, False)}
    for _ in range(7):
        flags = {(seen or d != 0, 3 in bits(d))
                 for seen, _ in flags for d in range(16)}
    assert flags == {(0, 0), (1, 0), (1, 1)}
    physical = Counter()
    direct = Counter()
    for seen, inc in flags:
        for d in range(16):
            for date in bits(d):
                prior = {j for j in bits(d) if j < date}
                need = {j + 1 for j in prior} | ({0} if inc else set())
                h = mask(bits(d) - prior)
                if seen or need:
                    physical[seen, inc, d, h, len(need), mask(need)] += 1
                else:
                    direct[seen, inc, d, h] += 1

    retained, tail = Counter(), Counter()
    for p in range(3):
        for d in range(1, 16):
            h = d
            while h:
                prior = d ^ h
                incoming = int(p == 2)
                m = 2 * prior + incoming
                assert m < 16
                key = (p != 0, incoming, d, h, m.bit_count(), m)
                if min(1, (p != 0) + prior.bit_count()) == 1:
                    retained[key] += 1
                if p or prior:
                    tail[key] += 1
                if not h & 7:  # The tail reuses the full-word operator here.
                    assert m == (2 * d + incoming) & 15
                h &= h - 1
    assert physical == retained == tail
    assert all(v == 1 for v in physical.values())
    assert len(physical) + len(direct) == 3 * 4 * 8
    groups = Counter(k[4] for k in physical)
    assert [groups[i] for i in range(5)] == [15, 37, 21, 7, 1]
    print("Retained groups", [groups[i] for i in range(5)], "direct", len(direct))

    roles, support = set(), Counter()
    for seen, inc, d, h, r, m in physical:
        date = min(bits(h))
        assert max(bits(m), default=-1) <= date
        assert bits(h) - {date} == {i for i in bits(d) if i > date}
        assert (h % 4 != 0) == (date <= 1)
        if r == 0:
            assert seen and not inc and d == h
        a = 2 * len(bits(m) & {0, 1})
        b = 2 * len(bits(m) & {2, 3})
        roles.add((a, b))
        for e in range(a, 9):
            for late in range(b, 9 - e):
                assert 2 * r == a + b <= e + late
                support[r] += 1
                for inner in range(1 << r):
                    mu = r + inner.bit_count()
                    assert r <= mu <= 2 * r <= e + late
    checks = 0
    for a, b in roles:
        for n in range(a + b, 29):
            for e in range(n + 1):
                split = comb(n, e) * perm(e, a) * perm(n - e, b)
                merged = perm(n, a + b) * comb(n - a - b, e - a) if e >= a else 0
                assert split == merged
                checks += 1
    print("Cap-eight splits", sum(support.values()), "side identities", checks)
    return {(min(bits(h)), h, r) for _, _, _, h, r, _ in physical}


def capacities(cases):
    packed = source("Uniform2754OrdinaryGapLimits.lean") + source("Alias29WaveNumbers.lean")
    caps = {int(q): int(z) for q, z in re.findall(r"def cap(\d+) : \S+ := (\d+)", packed)}
    window = arithmetic("uniform2754_ordinary_history_slots.py", "window", caps=caps)
    invoice = arithmetic("uniform2754_ordinary_history_invoice.py", "invoice", window=window)

    @cache
    def residual(q, t, h, width):
        if t + h == 46:
            return 0
        lag = 46 - t - h
        values = []
        while True:
            values.append(min(width, caps[q] // 65536**lag % 4096))
            if lag == 0 or width > 1024:
                break
            lag -= 1
            width *= 2
        val = values.pop()
        while values:
            val = min(values.pop(), (q + val) // 2)
        return val

    @cache
    def due(q, t, n):
        d = (t - 1) % 4
        if t <= 34:
            unpaid = (residual(q, t, 11, 1024) + 1) // 2
            depth = 8
        else:
            unpaid = residual(q, t, 10, 512)
            depth = min(7, 8 - d + (n <= 10) + (n <= 5))
        unit = 2**(9 - depth)
        return max(0, 512 - unpaid - q * unit - n * max(0, 2**(1 + d) - unit))

    checks = Counter()
    for q in range(3, 29):
        for c in range(q + 1):
            for d, h, r in cases:
                if 2 * r > c:
                    continue
                for mu in range(r, 2 * r + 1):
                    debit = (c - mu) * (2**(d + 1) - 2) + mu * (2**(d + 2) - 2)
                    for width in (512, 256):
                        base = max(0, width - window(q, 7 - d, width)
                                   - 2 * q - ((2 << d) - 2) * c)
                        charged = max(0, base - (2 << d) * mu)
                        expected = width - residual(q, 29 + d, 10, width) - 2 * q - debit
                        assert charged == max(0, expected)
                        checks["initial"] += 1
                        checks["zero initial"] += charged == 0
                    for i in bits(h) - {d}:
                        assert i > d
                        actual = max(0, invoice(q, 29 + i, q) - (2 << i) * mu)
                        assert actual == max(0, due(q, 29 + i, q) - mu * 2**(i + 1))
                        checks["later"] += 1
        for live in range(q + 1):
            for v in range(16):
                for i in bits(v):
                    limit = q
                    if i >= 2 and v == 2**i:
                        limit = min(10, q) if 6 <= live <= 10 else live
                    target = min(due(q, 33 + i, n) for n in range(limit + 1))
                    bucket = live if live <= 5 else 6 if live <= 10 else 7
                    lane = v if v not in (4, 8) else 16 + 2 * bucket + (v == 8)
                    cap = q if lane < 16 or lane >= 30 else min(
                        q, (lane - 16) // 2 if lane < 28 else 10
                    )
                    assert target == min(invoice(q, 33 + i, n) for n in range(cap + 1))
                    checks["late"] += 1
    print("Distinct date, suffix and count cases", len(cases), "capacities", dict(checks))
    return window, invoice


def tickets(t, far, radius, first):
    # Deduplicate by depth and credit before charging each set of offsets.
    by = defaultdict(set)
    top = 8 if t <= 34 else 7
    for j in range(int(first), top + 1):
        delta = 2**(9 - j)
        lo, hi = (512, 768) if far else (0, 512)
        xs = range(int(far), 2**j) if first else range(2**j // 2 + 1)
        for x in xs:
            cells = min(hi, (2 * x + 1) * delta) - max(lo, (2 * x - 1) * delta)
            amount = max(0, cells - 2**(9 - top))
            if amount:
                by[j, amount].add(x)
    ans = defaultdict(lambda: [0] * 4)
    for (j, amount), xs in by.items():
        a = len(xs) * 1024
        b = 1024 * 2**j // 2**min(9 if 0 in xs else 10, 44 - t)
        low = {2: 9, 4: 8}[radius]
        d = (t - 1) % 4
        fresh = 0 if t < 33 or 4 + d + j < low else 2**max(0, 11 - max(1 + d + j, low))
        for i, v in enumerate((a, b, a * fresh, b * fresh)):
            ans[amount][i] += v
    return dict(ans)


def fees():
    mark = arithmetic("uniform2754_ordinary_history_opt.py", "mark", duplicate=False, shifted=True)
    menu = arithmetic("Uniform2754ChainRimPrice.py", "menu", opt=SimpleNamespace(mark=mark))
    guide = source("Uniform2754ChainRimGuide.lean")

    def array(which):
        text = guide.split("def " + which + " :")[1].split("]")[0]
        return [int(x, 16) for x in re.findall("0x[0-9a-f]+", text)]

    planes, data = array("planes"), array("data")
    code = arithmetic("Uniform2754ChainRimGuideAudit.py", "code", planes=planes, data=data)
    nrows, moves = 0, Counter()
    for s in range(12):
        for far in range(2 if s < 4 else 1):
            for radius in (2, 4):
                y = tickets(29 + s if s < 4 else 25 + s, far, radius, s < 4)
                assert menu(s, far, radius) == y and len(y) <= 12
                if s < 4:
                    assert sorted(y) == [2, 6, 14, 30, 62, 126, 254]
                if s < 8:
                    assert all(c == d == 0 for a, b, c, d in y.values())
                nrows += len(y)
            if s == 4:  # Slot zero can never come strictly after the first date.
                continue
            for q in range(3, 29):
                for h in menu(s, far, 2):
                    j = (h + (4 if s >= 10 else 2)).bit_length() - 1
                    i = planes[12 * (q - 3) + s] // 1024**j % 1024
                    assert i < len(data)
                    for c in range(1, 513):
                        op = code(q, s, h, c)
                        assert op == data[i] // (4**(c - 1)) % 4 and op <= 2
                        moves[op] += 1
    print("Fee rows", nrows, "guide opcodes", sum(moves.values()))
    return menu, code


def support(cases, window, invoice, menu, code):
    """Replace sums by minima and products by sums of early ticket degrees."""
    @cache
    def scores(slot, far):
        return sorted(menu(slot, far, 2))

    feasible, rejected, first = Counter(), Counter(), {}
    counts = set()
    rows, used = set(), set()
    for q in range(3, 29):
        @cache
        def degree(s, far, i, n):
            if n <= 0:
                return 0
            if i < 0:
                return q + 1
            levels = scores(s, far)
            h = levels[i]
            op = code(q, s, h, n)
            if op == 0:
                return 0
            if op == 1:
                return 1 + min(degree(s, far, i, n - v) for v in levels[:i + 1])
            return min(m + degree(s, far, i - 1, n - m * h)
                       for m in range(min(q, (n + h - 1) // h) + 1))

        def start(slot, far, n):
            return degree(slot, far, len(scores(slot, far)) - 1, n)

        for d, h, r in sorted(cases):
            if q < 2 * r + 1:
                continue
            for c in range(2 * r, q + 1):
                if (c == 0 and h != 15) or (r == 4 and c != 8):
                    continue
                rows.add((q, c, r))
                best = q + 1
                for mu in range(r, 2 * r + 1):
                    debit = c * ((2 << d) - 2) + mu * (2 << d)
                    initial = min(far + start(d, far, w - window(q, 7 - d, w) - 2 * q - debit)
                                  for far, w in enumerate((512, 256)))
                    later = sum(start(4 + i, 0, invoice(q, 29 + i, q) - mu * (2 << i))
                                for i in bits(h) - {d})
                    best = min(best, initial + later)
                if best > q - c:
                    rejected[r] += 1
                else:
                    feasible[r] += 1
                    first.setdefault(r, q)
                    counts.add((q, r))
                    used.add((q, c, r))
        degree.cache_clear()
    assert [first[r] for r in range(5)] == [3, 4, 6, 8, 9]
    print("Early degree rejections", sum(rejected.values()), "of",
          sum(feasible.values()) + sum(rejected.values()), "first possible loads", first)
    print("Whole count rows excluded", len(rows - used), "of", len(rows))
    return counts


def profiles():
    spec = json.loads(source("UniformSum.json"))
    seq = [spec["top"], spec["second"]]
    for c, total, count in spec["middle"]:
        n = sum(sum(x) == total for x in product(range(c + 1), repeat=4))
        weights = [(i + 1) * count // n - i * count // n for i in range(n)]
        seq.append(([c] * 4, total, weights))
    assert all(seq[i] == seq[2] for i in range(3, 8))
    checked = 0
    totals = Counter()
    for w in (0, 1, 7, 8):
        limits, total, weights = seq[w]
        words = [x for x in product(*(range(c + 1) for c in limits)) if sum(x) == total]
        radix = sum(weights)
        for target, times in zip(words, weights, strict=True):
            if not times:
                continue
            # Start with the exact set of strict digit inequalities. Summing
            # supersets gives the CDF for each required subset of positions.
            f = [0] * 16
            for word, wt in zip(words, weights, strict=True):
                f[mask(i for i in range(4) if word[i] < target[i])] += wt
            for b in (1, 2, 4, 8):
                for j in range(16):
                    if not j & b:
                        f[j] += f[j | b]
            assert f[0] == radix and f[15] == 0
            for y in range(16):
                # Run.atom with denominator 16 times the radix, leaving the
                # arrival factor outside. j = 4 represents a survivor.
                def streak(i, j):
                    if j < 4 and j in bits(y):
                        return 0
                    prob = f[mask(set(range(i, j)) & bits(y))]
                    return prob * (2**i if j == 4 else 2**(3 - j + i))

                root = [streak(0, j) for j in range(5)]
                assert root[4] == f[y]
                assert sum(root[:4]) == sum((8 >> i) * f[y & ((1 << i) - 1)]
                                             for i in range(4) if not y >> i & 1)
                # Difference adjacent cumulative rows as in SmallDueInput.
                live, leave, sends = [0] * 5, [0] * 5, [0] * 5
                for i in reversed(range(4)):
                    live[i], leave[i], sends[i] = live[i + 1], leave[i + 1], sends[i + 1]
                    if not y >> i & 1:
                        leave[i] += 16 * radix
                    leave[i] += 16 * f[y & (1 << i)]
                    sends[i] += 16 * f[y & (1 << i)]
                    for j in range(i + 1, 5):
                        if y >> j & 1:
                            continue
                        digits = f[y & ((1 << j) - (2 << i))]
                        if j == 4:
                            live[i] += (2 << i) * digits
                        else:
                            leave[i] += (16 >> j << i) * digits
                    visit = 0 if i in bits(y) else 16 * radix
                    send = 16 * f[mask({i} & bits(y))]
                    joins = [streak(i + 1, j) for j in range(i + 1, 5)]
                    assert live[i] - live[i + 1] == joins[-1]
                    for boost in (0, 1, 2):
                        released = visit + boost * send + sum(joins[:-1])
                        delta = (boost - 1) * (sends[i] - sends[i + 1])
                        assert released == leave[i] - leave[i + 1] + delta
                        checked += 1
            totals[w] += 1
    print("Target profiles", sum(totals.values()), "release coefficients", checked)


def join(a, b):
    return 3 * ((a >= 2) + (b >= 2)) + (a in (1, 2)) + (b in (1, 2))


def major(code, n, hot):
    return [1 if i >= hot else 8 if i < code // 3 else 4 if i < code // 3 + code % 3 else 2
            for i in range(n)]


def cohort(tag, n):
    return ([8] * (tag in (2, 3)) + [4] * (tag in (1, 2)) + [2] * n)[:n]


def expanded6(rates):
    # For each label choose dormant, unrestricted arrival, late-only arrival
    # or common ticket. The chosen dormant labels have coefficient one.
    table = {(0, 0, 0): 1}
    for rate in rates:
        nxt = Counter(table)
        for (m, t, j), w in table.items():
            if m + t < 8:
                nxt[m + (rate == 8), t + (rate != 8), j] += w * rate
            nxt[m, t, j + 1] += w * rate
        table = nxt
    return table


def generated6(tag, b):
    # Tagged enumerates the two premiums, roll consumes the remaining ones.
    high = int(tag >= 2 and b > 0)
    mid = int(tag in (1, 2) and b > high)
    out = Counter()
    for i in range(min(8, b) + 1):
        for x in range(min(i, high) + 1):
            for y in range(min(i - x, mid) + 1):
                u = comb(b - high - mid, i - x - y) * 2**(i + 2 * x + y)
                code = 3 * (high - x) + mid - y
                row = [1]
                for w in major(code, b - i, b - i):
                    row = [a + w * v for a, v in zip(row + [0], [0] + row)]
                for j, v in enumerate(row):
                    if u:
                        out[x, i - x, j] += u * v
    return out


def tags():
    def dominates(x, y):
        return all(a >= b for a, b in zip(x, sorted(y, reverse=True), strict=True))

    lanes = joins = cutoff = 0
    for n in range(29):
        for tag in range(4):
            x = expanded6(cohort(tag, n))
            assert x == generated6(tag, n)
            lanes += len(x)
            for high, mid in product((0, 1), repeat=2):
                if high + mid > n or (high and tag not in (2, 3)) or (mid and tag not in (1, 2)):
                    continue
                actual = [8] * high + [4] * mid + [2] * (n - high - mid)
                assert dominates(cohort(tag, n), actual)
    # Deletion can only lose marks. Keep the largest possible survivors.
    for b in range(29):
        for c in range(29 - b):
            for tag_b, tag_c in product(range(4), repeat=2):
                rates = sorted(cohort(tag_b, b) + cohort(tag_c, c), reverse=True)
                for n in range(b + c + 1):
                    assert dominates(major(join(tag_b, tag_c), n, n), rates[:n])
                    joins += 1
                assert major(join(tag_b, 0), b + c, b) == cohort(tag_b, b) + [1] * c
                for include in (False, True):
                    bound = b + (c if include else 0)
                    fees = cohort(tag_b, b) + (cohort(tag_c, c) if include else [1] * c)
                    top = sorted(fees, reverse=True)
                    for n in range(b + c + 1):
                        carry = major(join(tag_b, tag_c if include else 0), n, min(n, bound))
                        assert dominates(carry, top[:n])
                        cutoff += 1
    print("Word-six lanes", lanes, "joined bounds", joins, "date checks", cutoff)
    assert sum(cohort(2, 2)) == 12 > sum(cohort(3, 2)) == 10


def totals(counts):
    def read(name):
        rows = list(csv.DictReader(source("Uniform2754" + name + ".csv", TABLES).splitlines()))
        assert len(rows) == 27
        return rows

    data = read("ChainDueGroupResults")
    old = read("SmallDueSplit")
    tail = read("ChainCompactWindowLedgerDueTail")
    with localcontext() as ctx:
        ctx.prec = 80
        sums = Counter()
        for q, (row, prev, over) in enumerate(zip(data[:-1], old[:-1], tail[:-1], strict=True), 3):
            assert int(row["q"]) == q == int(prev["load"]) == int(over["q"])
            assert Decimal(row["old"]) == Decimal(prev["allCounts"])
            bill = Decimal(0)
            for r in range(5):
                amount = Decimal(row[f"r{r}"])
                assert amount.is_finite() and amount >= 0 and ((q, r) in counts or amount == 0)
                sums[r] += amount
                bill += amount
            assert abs(bill - Decimal(row["retained"])) < Decimal("1e-25")
            assert abs(bill - Decimal(row["old"]) - Decimal(row["delta"])) < Decimal("1e-25")
            sums["old"] += Decimal(row["old"])
            sums["duty8"] += Decimal(over["duty8"])
        retained = sum(sums[i] for i in range(5))
        delta = retained - sums["old"]
        for i in range(5):
            assert abs(sums[i] - Decimal(data[-1][f"r{i}"])) < Decimal("1e-24")
        for col, v in {"retained": retained, "old": sums["old"], "delta": delta}.items():
            assert abs(v - Decimal(data[-1][col])) < Decimal("1e-24")
        assert abs(sums["duty8"] - Decimal(tail[-1]["duty8"])) < Decimal("1e-24")
        print("Retained", retained, "delta", delta, "overflow", sums["duty8"])
        print("With 0.000314 pruning", retained + sums["duty8"] + Decimal("0.000314"))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the audit assertions execute.")
    cases = partition()
    counts = support(cases, *capacities(cases), *fees())
    profiles()
    tags()
    totals(counts)
