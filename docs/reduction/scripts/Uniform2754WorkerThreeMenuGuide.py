"""Integer policy selection and four fee fields for the menu bounds."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import factorial
from pathlib import Path
import re
from Uniform2754WorkerThreeEarlyWave import cap as wave_cap


@cache
def cap(q):
    assert 3 <= q <= 28
    if q == 28:
        return wave_cap(q)
    src = Path(__file__).resolve().parents[3] / "src"
    data = (src / "Uniform2754OrdinaryGapLimits.lean").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "6a66cf2db14cf3b937d519ac87c32fa54a2dfab62897bddf399a19a38ed16055"
    )
    (word,) = re.findall(rf"^def cap{q} : ℕ := (\d+)$", data.decode(), re.M)
    return int(word)


@cache
def window(q, n, w):
    value = min(w, (cap(q) >> (16 * n)) % 4096)
    if n and w <= 1024:
        value = min(value, (q + window(q, n - 1, 2 * w)) // 2)
    return value


@cache
def invoice(q, t, n):
    assert 30 <= t <= 36 and 0 <= n <= q
    d = (t - 1) % 4
    if t <= 34:
        j = 8
        residual = (window(q, 35 - t, 1024) + 1) // 2
    else:
        j = min(7, 8 - d + (n <= 10) + (n <= 5))
        residual = window(q, 1, 512) if t == 35 else 0
    loss = 1 << (9 - j)
    return max(0, 512 - residual - q * loss - n * max(0, (2 << d) - loss))


@cache
def menu(slot, far, radius):
    assert slot in range(12) and slot != 4 and radius in (2, 4)
    t = slot + 25
    start = slot < 4
    lo, hi = (512, 768) if far else (0, 512)
    top = 7 if t > 34 else 8
    costs = defaultdict(Counter)
    for j in range(int(start), top + 1):
        half = 512 >> j
        groups = Counter()
        for x in range(1 << j if start else (1 << j) // 2 + 1):
            v = (
                min(hi, (2 * x + 1) * half)
                - max(lo, (2 * x - 1) * half)
                - (1 << (9 - top))
            )
            if v > 0:
                groups[v] += 1
        for v, count in groups.items():
            a = count << 10
            if start:
                b = (1 << j) * (1 + (not far and v == half - 2))
                weight = 0
            else:
                edge = v == half - (1 << (9 - top))
                b = 1 << (10 + j - min(44 - t, 9 if edge else 10))
                age = t + j - 29
                need = 9 if radius == 2 else 8
                weight = (
                    (1 << max(0, 11 - max(need, age - 3)))
                    if t > 32 and age >= need
                    else 0
                )
            for i, n in enumerate((a, b, a * weight, b * weight)):
                costs[v][i] += n
    return {v: tuple(costs[v][i] for i in range(4)) for v in sorted(costs)}


def choose(q, fees, roots, guide):
    unit = 1 << 1536
    levels = list(fees)
    # Choose cheap actions approximately. All price checks are separate.
    cost = {h: (2 * a * q + 3 * b * 2049) for h, (a, b, _, _) in fees.items()}
    den = 2048 * 2049

    @cache
    def visit(i, r):
        if r <= 0:
            return unit
        if i < 0:
            return 0
        h = levels[i]
        prior = guide.get((h, r))
        if prior == 0:
            return unit
        best, action = unit, 0
        value = 0
        for v in levels[: i + 1]:
            value += cost[v] * min(r, v) * visit(i, r - v) // (r * den)
            if prior is None and value >= best:
                break
        else:
            if prior == 1:
                return value
            best, action = value, 1
        if h >= 14:
            value = 0
            for m in range(1 + (r + h - 1) // h):
                value += (
                    cost[h] ** m * visit(i - 1, r - m * h) // (den**m * factorial(m))
                )
                if prior is None and value >= best:
                    break
            else:
                best, action = value, 2
        assert prior is None or action == prior
        guide[h, r] = action
        return best

    for r in roots:
        visit(len(levels) - 1, r)
    visit.cache_clear()


@cache
def policy(q, slot):
    guide = {}
    if slot >= 5:
        choose(q, menu(slot, False, 2), range(1, 513), guide)
    else:
        for counts in (range(1, min(12, q) + 1) if slot else (q,), range(q + 1)):
            for far, size in ((True, 256), (False, 512)):
                base = size - window(q, 7 - slot, size) - 2 * q
                roots = [base - n * ((2 << slot) - 2) for n in counts]
                choose(q, menu(slot, far, 2), roots, guide)
    return guide


def code(q, slot, h, r):
    assert 1 <= r <= 512
    return policy(q, slot).get((h, r), 0)


def policy_bytes(q):
    result = bytearray()
    for s in range(12):
        if s == 4:
            continue
        levels = sorted(menu(s, False, 2), reverse=True)
        if s < 4:
            assert levels == sorted(menu(s, True, 2), reverse=True)
        for h in levels:
            for r in range(1, 513):
                result.append(code(q, s, h, r))
    assert len(result) == 41984
    return bytes(result)
