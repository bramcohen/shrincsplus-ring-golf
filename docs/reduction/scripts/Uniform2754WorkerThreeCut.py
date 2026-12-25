"""Check the first prescribed turn, the interior days that follow, and the extra fees."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import P, pin, step, upper
from Uniform2754WorkerThreeTurn import reaches

A = Q(1, 1024)


def children(center, target):
    sibling = step(center, 1 - target)
    cold = (2 * center + 1026 - 2 * target) % P
    hot = (2 * center + 1025) % P
    assert len({cold, hot, sibling}) == 3
    expected = {step(sibling, 0), step(sibling, 1)}
    assert {step(cold, 0), step(cold, 1)} & expected == {step(sibling, 1 - target)}
    assert {step(hot, 0), step(hot, 1)} & expected == {step(sibling, target)}
    return cold, hot


def geometry():
    stats = Counter()
    for i in range(10):
        length = 11 - i
        for p in range(1 << length):
            turns = tuple((p >> d) & 1 for d in reversed(range(length)))
            u, v = turns[:2]
            cold, hot = children(0, u)
            for x in range((1 << i) + 1):
                stats["pins"] += 1
                goal = pin(i, x, p)
                assert not reaches(u, goal, 10)
                can_c = reaches(cold, goal, 10)
                can_h = reaches(hot, goal, 10)
                assert can_c != can_h
                if i == 9:
                    # Here the cut itself is on j-1.
                    continue
                stats["interior"] += 1
                assert not can_h or u == v
                stats["hot"] += can_h
                stats["cold"] += can_c
                center = u
                for d in range(1, length - 1):
                    bit = turns[d]
                    lag = 11 - d
                    direct = (center + 1025 - bit) % P
                    enter = (center + 1024 + bit) % P
                    c, h = children(center, bit)
                    assert not reaches(center, goal, lag)
                    assert not reaches(enter, goal, lag)
                    assert not reaches(h, goal, lag - 1)
                    if reaches(direct, goal, lag):
                        assert d == 1
                        z = (goal - (direct << lag)) % P
                        turn = z >> (lag - 1)
                        assert step(direct, 1 - turn) == step(center, 1 - bit)
                        assert step(direct, turn) != step(center, 1 - bit)
                        stats["send"] += 1
                    if reaches(c, goal, lag - 1):
                        assert d == 1 and (bit == turns[d + 1]) == (i < 8)
                        stats["later cold"] += 1
                    stats["later days"] += 1
                    center = step(center, bit)
    return stats


def short_paths():
    """Earlier entries and grants exclude the parent for a later grant."""
    cases = 0
    for gap in (1, 2, 3):
        for target in product((0, 1), repeat=gap + 1):
            # A centered start includes an earlier entry. For the other start
            # test both turns from the off-center sibling parent.
            for start in (0, 1025 - target[0]):
                for turns in product((0, 1), repeat=gap):
                    center, owner = 0, start
                    for bit, u in zip(target[:-1], turns, strict=True):
                        center, owner = step(center, bit), step(owner, u)
                    y = (owner - center) % P
                    assert y not in (1024, 1025, 1026 - 3 * target[-2])
                    assert owner != (center + 1025 - target[-1]) % P
                    if start:
                        assert y != 0
                    cases += 1
    return cases


def active_fees(q, m, first):
    """Cold, warm and separate repeat charge on a fully active interior day."""
    unit = 1 << 30

    def up(x):
        return -((-x * unit) // 1)

    base = Q(q * (q - 1), 2048**2)
    extra = up(Q(m * (q - m), 511 * 2048))
    other = up(Q(m * (m - 1), 2 * 511**2))
    b = 1 if first and m == 3 else m
    direct = up(3 * m * A / 2) + up(b * (Q(1, 511) - 3 * A / 2))
    pair = up(Q(b * (q - 1), 255 * 511))
    cold = up(base) + direct + extra + other + pair
    warm = up(base / 4) + (extra + 3) // 4
    assert 0 < warm + pair < unit and cold < unit
    assert 2 * A * b <= Q(direct, unit)
    assert Q(cold, unit) >= base + 2 * A * b
    assert Q(warm, unit) >= base / 4
    assert Q(pair, unit) >= 8 * A * A * b * (q - 1)
    return cold, warm, pair


def fees():
    rows = [active_fees(q, m, first) for q in range(4, 30)
            for m in range(1, q + 1) for first in (False, True)]
    return len(rows), tuple(map(max, zip(*rows)))


def site_rates():
    # Denominators are at block entry, before testing any particular owner.
    cases = peaks = 0
    for b in (0, 4, 5, 6):
        first = 11 if b else 10
        for h in range(b, 43 + b):
            den = 2**h - (2**(h - b) if b else 0)
            den -= sum(2 * upper(i) * 2**(h - i) for i in range(first, h))
            assert den > 0
            rates = [Q(upper(h + d), den * 2**d) if h + d >= first else Q(0)
                     for d in range(5)]
            assert max(rates) <= A
            for d in range(1, 4):
                silence = 1 - sum(3 * p / 2 for p in rates[:d])
                assert 2 * rates[d] <= 2 * A * silence
                if rates[d] > Q(5, 9) * A:
                    assert silence == 1 and rates[d] == A
                    peaks += 1
                cases += 1
    return cases, peaks


def pairs():
    cases = tight = 0
    for q in range(4, 30):
        for m in range(1, q + 1):
            # Two classes suffice. At the first cut at most one owner is active.
            # From the next day on, s counts lag-ten and t lag-eleven heads.
            for first in (False, True):
                bound = 1 if first and m == 3 else m
                for s in range(bound + 1):
                    for t in range(m - s + 1):
                        free = q - s - t
                        # Products in units of A^2. Maximize the number
                        # of opposite orientations among t same-cut heads.
                        charge = s * (8 * t + 4 * free) + 4 * (t * t // 4)
                        assert charge <= 8 * bound * (q - 1)
                        if charge == 8 * bound * (q - 1):
                            assert (q, m, first, s, t) == (4, 3, True, 1, 2)
                            tight += 1
                        cases += 1
                assert 8 * A * A <= Q(1, 255 * 511)
                assert 2 * bound * A <= 3 * m * A / 2 + bound * (Q(1, 511) - 3 * A / 2)
                assert (1 - 2 * bound * A) * 17 >= 16
    return cases, tight


def masks():
    # Keep one chosen set of pair days U. Only missing direct demands
    # require the independent coin. Then also exclude coins on days in U.
    cases = 0
    for nums in ((0, 0, 0, 0), (1, 2, 1, 0), (1, 3, 5, 7), (29, 29, 29, 29)):
        weights = []
        for mask in range(16):
            mass = 1
            for d, n in enumerate(nums):
                mass *= n if mask & (1 << d) else 512 - n
            weights.append(mass)
        assert sum(weights) == 512**4
        for roles in product(range(4), repeat=4):
            # 0 absent, 1 chosen pair, 2 direct supplied, 3 direct missing.
            chosen = sum(1 << d for d, role in enumerate(roles) if role == 1)
            missing = sum(1 << d for d, role in enumerate(roles) if role == 3)
            raw = clear = 0
            for mask, mass in enumerate(weights):
                if not missing & ~mask:
                    raw += mass
                    if not chosen & mask:
                        clear += mass
            keep = 1
            for d, n in enumerate(nums):
                if chosen & (1 << d):
                    keep *= 512 - n
            r = chosen.bit_count()
            assert raw * keep == clear * 512**r
            assert raw * 16**r <= clear * 17**r
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    counts = geometry()
    assert counts == {"pins": 24572, "interior": 22520, "hot": 11242, "cold": 11278,
                      "send": 22484, "later cold": 11224, "later days": 124936}
    print("geometry", dict(counts))
    print("short paths", short_paths())
    print("active rates and maxima", *fees())
    print("rates, peaks", *site_rates())
    print("label counts, tight cases", *pairs())
    print("masks", masks())
