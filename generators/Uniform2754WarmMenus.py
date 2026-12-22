"""Generate integer proposals for the warm endpoint menus.

The guide chooses between stopping, drawing and splitting. The replay
uses integer arithmetic with upward rounding. Lean checks each proposal.
"""

from collections import defaultdict
from functools import cache
from math import factorial
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
shifted, duplicate = True, False
caps = {
    int(q): int(z)
    for q, z in re.findall(
        r"def cap(\d+) : ℕ := (\d+)",
        (ROOT / "src/Uniform2754OrdinaryGapLimits.lean").read_text(),
    )
}


def window(q, n, w):
    v = min(w, (caps[q] >> (16 * n)) % 4096)
    return min(v, (q + window(q, n - 1, w * 2)) // 2) if n and w <= 1024 else v


def invoice(q, t, n):
    d = (t - 1) % 4
    J = 8 if t <= 34 else min(7, 8 - d + (n <= 10) + (n <= 5))
    # For t+h=46 the local-known residual vanishes, including t=36,h=10.
    if t <= 34:
        v = (window(q, 35 - t, 1024) + 1) // 2
    else:
        v = window(q, 36 - t, 512) if t < 36 else 0
    return max(0, 512 - v - (q << (9 - J)) - n * max(0, (2 << d) - (1 << (9 - J))))


@cache
def mark(w):
    rows = defaultdict(int)
    for j in range(0 if duplicate and w == 768 else 1, 9):
        for x in range(1 << j):
            d = 512 >> j
            score = (
                min(w, (2 * x + 1) * d)
                - max(512 if shifted and w == 768 else 0, (2 * x - 1) * d)
                - 2
            )
            if score > 0:
                rows[j, score] += 1
    return rows


def pair(w, lo, hi, r):
    a = b = 0.0
    for (j, v), n in mark(w).items():
        if lo < v <= hi:
            f = min(v, r) / r
            a += f * n
            b += (
                f
                * (1 << j)
                / (512 if (not shifted or w == 512) and v == (512 >> j) - 2 else 1024)
            )
    return a, b


def later(t):
    J = 8 if t <= 34 else 7
    groups = defaultdict(list)
    for j in range(J + 1):
        for x in range((1 << j) // 2 + 1):
            h = 512 >> j
            v = min(512, (2 * x + 1) * h) - max(0, (2 * x - 1) * h) - (1 << (9 - J))
            if v > 0:
                groups[j, v].append(x)
    fees = defaultdict(lambda: [0, 0.0])
    for (j, v), xs in groups.items():
        fees[v][0] += len(xs)
        fees[v][1] += (1 << j) / (1 << min(44 - t, 9 if 0 in xs else 10))
    return dict(fees)


def actions(q, roots, scores, pair, policy, lock):
    @cache
    def solve(i, r):
        if r <= 0:
            return 1.0
        if i < 0:
            return 0.0
        h = scores[i]
        fixed = policy.get((h, r))
        if fixed == 0:
            return 1.0
        best = 1.0
        action = 0
        z = 0.0
        for v in scores[: i + 1]:
            a, b = pair(v, r)
            z += (a * q / 2049 + b * 1.5) * solve(i, r - v)
            if z >= best and fixed is None:
                break
        else:
            if fixed == 1:
                return z
            best = z
            action = 1
        if h >= 14:
            a, b = pair(h, 1)
            val = a * q / 2049 + b * 1.5
            z = 0.0
            for m in range((r + h - 1) // h + 1):
                z += val**m * solve(i - 1, r - m * h) / factorial(m)
                if z >= best and fixed is None:
                    break
            else:
                best = z
                action = 2
        if lock and fixed is not None:
            assert fixed == action
        policy[h, r] = action
        return best

    for k in roots:
        solve(len(scores) - 1, k)
    solve.cache_clear()


def first(q, d):
    # Both initial branches must use the same decision at the same h and k.
    policy = {}
    for full, w in [(False, 768), (False, 512), (True, 768), (True, 512)]:
        size = 256 if w == 768 else 512
        start = size - window(q, 7 - d, size) - 2 * q
        roster = range(q + 1) if full else (range(1, min(q, 12) + 1) if d else [q])
        roots = [start - ((2 << d) - 2) * j for j in roster]
        scores = sorted(set(v for j, v in mark(w)))
        actions(q, roots, scores, lambda v, r: pair(w, v - 1, v, r), policy, True)
    return policy


def rest(q, t):
    fees = later(t)
    policy = {}

    def pair(v, r):
        a, b = fees[v]
        return a * (min(v, r) / r), b * (min(v, r) / r)

    actions(q, range(1, 513), sorted(fees), pair, policy, False)
    return policy


@cache
def policy(q, slot):
    return first(q, slot) if slot < 4 else rest(q, slot + 25)


def code(q, slot, h, r):
    return policy(q, slot).get((h, r), 0)


UNIT = 1 << 160
ONE = {(0, 0, 0): UNIT}
DEN = (1020 * 32400**2) ** 79


@cache
def menu(slot, far, radius):
    costs = defaultdict(lambda: [0, 0, 0, 0])
    if slot < 4:
        for (j, v), n in mark(768 if far else 512).items():
            costs[v][0] += 1024 * n
            costs[v][1] += (1 << j) * (2 if not far and v == (512 >> j) - 2 else 1)
    else:
        t = 25 + slot
        J = 8 if t <= 34 else 7
        for j in range(J + 1):
            h = 512 >> j
            groups = defaultdict(list)
            for x in range((1 << j) // 2 + 1):
                v = min(512, (2 * x + 1) * h) - max(0, (2 * x - 1) * h) - (1 << (9 - J))
                if v > 0:
                    groups[v].append(x)
            age = t + j - 29
            need = {2: 9, 4: 8}[radius]
            weight = (
                0 if age < need or t <= 32 else 1 << max(0, 11 - max(need, age - 3))
            )
            for v, xs in groups.items():
                a = 1024 * len(xs)
                b = (1 << j) << (10 - min(44 - t, 9 if 0 in xs else 10))
                for p, x in enumerate((a, b, a * weight, b * weight)):
                    costs[v][p] += x
    return dict(costs)


def add(out, row, mul=1, div=1, up=True):
    for index, v in row.items():
        y = (v * mul + (div - 1 if up else 0)) // div
        if y:
            out[index] += y


def push(q, pad, row, fees, chosen=False):
    a, b, c, d = fees
    out = defaultdict(int)
    for (n, i, s), x in row.items():
        if n >= q:
            continue
        k = 12 if chosen and n == 0 else pad
        out[n + 1, i, s] += x * max(a, k * b)
        if b:
            out[n + 1, i + 1, s] += x * b
        if c or d:
            out[n + 1, i, s + 1] += x * max(c, k * d)
        if d:
            out[n + 1, i + 1, s + 1] += x * d
    return out


def product(q, L, R, up):
    out = defaultdict(int)
    for (n, i, s), x in L.items():
        for (m, j, t), y in R.items():
            if n + m <= q:
                out[n + m, i + j, s + t] += x * y
    ans = defaultdict(int)
    add(ans, out, 1, UNIT, up)
    return ans


@cache
def group(q, slot, far, rad, pad, chosen, cap, up):
    fees = menu(slot, far, rad)
    levels = sorted(fees)

    @cache
    def solve(i, r):
        if r <= 0:
            return ONE
        if i < 0:
            return {}
        h = levels[i]
        op = code(q, slot, h, r)
        if op == 0:
            return ONE
        out = defaultdict(int)
        if op == 1:
            for v in levels[: i + 1]:
                z = push(q, pad, solve(i, r - v), fees[v], chosen)
                (
                    add(out, z, ((min(v, r) << 32) + r - 1) // r)
                    if q >= 8
                    else add(out, z, min(v, r), r, up)
                )
        else:
            assert op == 2
            for m in range(min(q, (r + h - 1) // h) + 1):
                z = solve(i - 1, r - m * h)
                for _ in range(m):
                    z = push(q, pad, z, fees[h], chosen)
                (
                    add(out, z, ((1 << (32 * m)) + factorial(m) - 1) // factorial(m))
                    if q >= 8
                    else add(out, z, 1, factorial(m), up)
                )
        return out

    value = solve(len(levels) - 1, cap)
    solve.cache_clear()
    return value


@cache
def initial(q, d, count, muted, pad, up):
    withheld = ((2 << d) - 2) * count + (2 << d) * muted
    value = defaultdict(int)
    for far, size in [(False, 512), (True, 256)]:
        cap = size - window(q, 7 - d, size) - 2 * q - withheld
        x = group(q, d, far, 2, pad, False, cap, up)
        add(
            value,
            push(q, pad, x, (1024, 2, 0, 0)) if far else x,
            (1 << 32) if far and q >= 8 else 1,
        )
    return value


@cache
def begin(q, d, count, muted, pad, m, up):
    x = initial(q, d, count, muted, pad, up)
    for i in range(d + 1, 4):
        if (m >> i) & 1:
            cap = invoice(q, 29 + i, q) - muted * (2 << i)
            x = product(q, x, group(q, 4 + i, False, 2, pad, False, cap, up), up)
    return x


@cache
def finish(q, live, rad, pad, v, up):
    used = live if live <= 5 or live > 10 else min(q, 10)
    limit = used if v in (4, 8) else q
    answer = ONE
    for i in reversed(range(4)):
        if not ((v >> i) & 1):
            continue
        cap = min(invoice(q, 33 + i, n) for n in range(limit + 1))
        dst = defaultdict(int)
        for chosen in (False, True):
            rest = {k: w for k, w in answer.items() if (k[0] == 0) == chosen}
            if not rest:
                continue
            left = group(q, 8 + i, False, rad, pad, chosen, cap, up)
            add(dst, product(q, left, rest, up))
        answer = dst
    return answer


def suggest(front, q=5, tight=False):
    out = {}
    for m in range(1 if front else 0, 16):
        d = (m & -m).bit_length() - 1
        for c in range(q + 1 if front else q - 1):
            row = (
                begin(q, d, c, 0, 170, m, True)
                if front
                else finish(q, c, 2, 104, m, True)
            )
            for (a, h, s), v in row.items():
                if not v or s > q - 2 or (q == 7 and front and a + c > q):
                    continue
                e = (
                    v * (65536 + 1) * (1 << (32 * a + (0 if tight else 11 * s)))
                    + (1 << 176)
                    - 1
                ) >> 176
                if q <= 4:
                    exponent = (v - 1).bit_length() - 160 - 10 * a
                    e = 1 << (42 * a + 11 * s + exponent)
                if not a:
                    e = 1
                k = (m.bit_count(), a) if front else (m.bit_count(), s, a)
                r = out.setdefault(k, [-999] * (a + 1))
                r[h] = max(r[h], e)
    assert all(min(r) > -999 for r in out.values())
    return out


def encode(x):
    shift = max(0, x.bit_length() - 28)
    m = (x + (1 << shift) - 1) >> shift
    if m == 1 << 28:
        m >>= 1
        shift += 1
    assert shift < 2048
    return (shift << 29) + m


def band(q, m, k):
    if q >= 9:
        if m == 8 and k >= 5:
            return 6
        if (m == 8 and k >= 2) or (m == 4 and k >= 4):
            return 5
    return m.bit_count()


def menus(q, front):
    values = defaultdict(int)
    for m in range(int(front), 16):
        d = (m & -m).bit_length() - 1
        for k in range(q + 1):
            row = (
                begin(q, d, k, 0, 170, m, True)
                if front
                else finish(q, k, 2, 104, m, True)
            )
            b = band(q, m, k) if front else (5 if m in (4, 8) else m.bit_count())
            for (a, h, s), v in row.items():
                if front and a + k > q:
                    continue
                key = (b, a, s * (a + 1) + h)
                values[key] = max(values[key], v // UNIT)
    packed = defaultdict(int)
    for (b, a, i), x in values.items():
        if x:
            packed[b, a] |= encode(x) << (40 * i)
    return packed


def decode(word, i):
    slot = (word >> (40 * i)) % (1 << 40)
    return (slot % (1 << 29)) << (slot >> 29)


def prices(q, left, right):
    from math import comb, perm

    out = {}
    for f in range(1, 5 if q == 8 else 7):
        for g in range(6):
            cells = defaultdict(int)
            for a in range(q + 1):
                for h in range(a + 1):
                    u = decode(left.get((f, a), 0), h) << (42 * (q - a))
                    if not u:
                        continue
                    for e in range(q + 1):
                        for s in range(e + 1):
                            for j in range(e + 1):
                                v = decode(right.get((g, e), 0), s * (e + 1) + j) << (
                                    42 * (q - e)
                                )
                                if not v:
                                    continue
                                for r in range(min(h, e - s) + 1):
                                    p = a + e - s - r
                                    y = h - r + j
                                    if s + p <= q and y <= s + p:
                                        index = (q + 1) ** 2 * s + (q + 1) * p + y
                                        cells[index] += (
                                            u * v * comb(h, r) * perm(e - s, r)
                                        )
            out[f, g] = sum(encode(x) << (40 * i) for i, x in cells.items())
    return out


def coefficients(q, front, tight=True):
    entries = suggest(front, q, tight)
    return {k + (j,): x for k, xs in entries.items() for j, x in enumerate(xs)}


def emit(out, name, load=None, **tables):
    template = "TraceLagHornerAnyQ9" if load else name
    path = Path(__file__).with_name("warm") / (template + ".lean.in")
    body = path.read_text()
    if load:
        body = body.replace("Small.L9", f"Small.L{load}").replace(
            "⟨9,by", f"⟨{load},by"
        )
    for key, rows in tables.items():
        lines = []
        for args, value in (
            sorted(rows.items())
            if name != "Four" and not name.endswith("Menus")
            else rows.items()
        ):
            arg = ", ".join(map(str, args))
            literal = str(value) if len(args) > 2 else hex(value)
            lines.append(f"  | {arg} => {literal}")
        assert body.count("@" + key + "@") == 1
        body = body.replace("@" + key + "@", "\n".join(lines))
    header = (
        f"-- Generated by generators/Uniform2754WarmMenus.py from generators/warm/{path.name}\n"
        "-- and src/Uniform2754OrdinaryGapLimits.lean.\n"
    )
    dest = out / ("Uniform2754ChainWarmProof" + name + ".lean")
    dest.write_text(header + body)
    return dest


def generate(out):
    for q, name in [(3, "Bulk"), (4, "Four")]:
        yield emit(out, name, upF=coefficients(q, True), upG=coefficients(q, False))
    yield emit(
        out,
        "FiveMenus",
        upF=coefficients(5, True),
        upG=coefficients(5, False, False),
        tight=coefficients(5, False),
    )
    for q, name in [(6, "SixMenus"), (7, "SevenMenus")]:
        yield emit(out, name, upF=coefficients(q, True), upG=coefficients(q, False))
    for q in (8, 9, 10, 11):
        left, right = menus(q, True), menus(q, False)
        quotes = prices(q, left, right)
        if q == 8:
            yield emit(out, "TraceLagHornerMenuQ8", left=left, right=right)
            yield emit(out, "TraceLagHornerMenuQ8Quote", maskPrices=quotes)
        else:
            yield emit(
                out,
                f"TraceLagHornerAnyQ{q}",
                load=q,
                earlyData=left,
                lateData=right,
                prices=quotes,
            )


if __name__ == "__main__":
    import argparse
    import hashlib

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    for file in generate(args.out):
        print(hashlib.sha256(file.read_bytes()).hexdigest(), file.name, sep="  ")
