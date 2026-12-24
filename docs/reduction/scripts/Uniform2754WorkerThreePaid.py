"""Finite accounting checks for WorkerThreePaid.  Python 3.11+, standard library.

All states here are abstract tables, tapes and indicators. No scheme or
service is instantiated. Run without -O so the checks are active.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


def schedules(length, available, radix):
    """Branch on an earlier tape word. A cell cannot be consumed twice."""
    if not length:
        yield None
        return
    for cell in (None, *available):
        remaining = tuple(k for k in available if k != cell)
        for children in product(schedules(length - 1, remaining, radix), repeat=radix):
            yield cell, children


def keys(s, tape):
    for d in tape:
        yield s[0]
        s = s[1][d]


def descend(s, table, tape):
    t = list(table)
    w = list(tape)
    for i in reversed(range(len(w))):
        k = tuple(keys(s, w))[i]
        if k is not None:
            t[k], w[i] = w[i], t[k]
    return tuple(t), tuple(w)


def ascend(s, table, tape):
    t = list(table)
    w = list(tape)
    for i in range(len(w)):
        k = tuple(keys(s, w))[i]
        if k is not None:
            t[k], w[i] = w[i], t[k]
    return tuple(t), tuple(w)


def exchanges(radix, n):
    words = range(radix)
    cells = (0, 1)
    pairs = list(product(product(words, repeat=2), product(words, repeat=n)))
    plans = count = 0
    for s in schedules(n, cells, radix):
        plans += 1
        images = set()
        for t, d in pairs:
            w, e = descend(s, t, d)
            assert ascend(s, w, e) == (t, d)
            slots = list(keys(s, d))
            assert all(k is None or w[k] == d[i] for i, k in enumerate(slots))
            assert all(k in slots or w[k] == t[k] for k in cells)
            for i, k in enumerate(slots):
                assert d[i] == (e[i] if k is None else w[k])
            images.add((w, e))
            count += 1
        assert images == set(pairs)
    print("exchanges", radix, n, "schedules", plans, "pairs", count)


def remaining(loss, premium, fee):
    c = loss + premium
    return (0 if c >= 1 else fee) - max(0, c - 1)


def optimization():
    # A two-element fibre. Fees in half-units. Also test a compare
    # requirement that can bind on already paid paths.
    count = strict = overlap = 0
    for v in (0, 1):
        for flat in product((0, 1), repeat=6):
            cases = list(zip(flat[:2], flat[2:4], flat[4:], strict=True))
            predicted = sum(v * int(l or p) + l * p for l, p, _ in cases)
            full = sum(v - remaining(l, p, v) for l, p, _ in cases)
            assert predicted == full
            best = -100
            for kept in range(v + 1):
                for fees in product((0, F(1, 2), 1, 2), repeat=2):
                    if any(
                        fee < kept and (not (l or p) or other)
                        for (l, p, other), fee in zip(cases, fees, strict=True)
                    ):
                        continue
                    best = max(
                        best,
                        sum(
                            kept - remaining(l, p, fee)
                            for (l, p, _), fee in zip(cases, fees, strict=True)
                        ),
                    )
            assert full == best <= sum(l + p for l, p, _ in cases)
            strict += int(v == 1 and 0 < best < 2)
            overlap += int(v == 0 and best > 0)
            count += 1
    assert min(strict, overlap) > 0
    print("fee comparisons", count, "strictly partial", strict, "overlap only", overlap)


def summary(code):
    """Probability of a mark on the fixed prefix, including its last prompt."""
    no_mark = F(1)
    for k in code:
        if k == "F":
            no_mark = F(0)
        if k in "RY":
            no_mark *= F(2, 3)
        if k == "S":
            no_mark *= F(1, 3)
        if k in "XY":
            break
    return 1 - no_mark


def fixed_logs():
    # F,A are assigned (marked, unmarked). R,S are unassigned
    # targets with unequal probabilities. N has no target.
    # X and Y stop, with no target and a target of mass 1/3 respectively.
    patterns = Counter()
    for code in product("FARSNXY", repeat=3):
        prefix = summary(code)
        stop = next((i for i, k in enumerate(code) if k in "XY"), None)
        for loss, alarm in product((0, 1), repeat=2):
            paid = double = prefix_marked = 0
            for tape in product(range(3), repeat=3):
                marked = False
                for kind, d in zip(code, tape, strict=True):
                    marked |= (
                        kind == "F" or kind in "RY" and d == 0 or kind == "S" and d != 0
                    )
                    if kind in "XY":
                        break
                prefix_marked += int(marked)
                if stop is not None and stop < 2:
                    # The next target depends on the reply at the stop.
                    marked |= tape[stop] == tape[stop + 1]
                l = bool(loss or stop is not None)
                p = bool(alarm or marked)
                paid += int(l or p)
                double += int(l and p)
            assert F(prefix_marked, 27) == prefix
            if stop is not None:
                assert paid == 27
                assert prefix <= F(double, 27) <= 1
                patterns["stopped"] += 1
                continue
            premium = 1 if alarm else prefix
            assert F(paid, 27) == (1 if loss else premium)
            assert F(double, 27) == loss * premium
            assert (prefix == 1) == ("F" in code)
            patterns["complete"] += 1
    print("path cases", dict(patterns))


def substitution():
    # Express all probabilities on each fibre in thirds. A held valid
    # copy that is unpaid consumes a unit of the side fee.
    count = strict = 0
    for v, keep in ((0, 0), (1, 0), (1, 1)):
        for mask in product((0, 1, 2), repeat=3):
            q = sum(code > 0 for code in mask)
            double = mask.count(2)
            receipt = keep * (3 - q)
            credit = (v - keep) * q + double
            best = v * q + double
            assert best == 3 * keep - receipt + credit
            assert 3 * keep + credit <= best + receipt
            count += 1
            strict += int(credit > 0)
    print("credit identities", count, "positive increments", strict)


def budget():
    m = F((2**64 + 130) // 131, 2**185)
    assert 0 < 24 * m < 1
    checks = 0
    for n in (1, 2, 2**40 - 1, 2**40, 2**40 + 1, 2**127):
        stage = F(17 * n, 2**256)
        retry = F(n, 2**272)
        limit = n * (17 * F(1, 2**128) ** 2 + F(4, 2**272))
        assert limit - stage - retry == 3 * retry
        for used in (F(0), F(1, 3), F(1, 2), F(1)):
            assert used * limit <= limit
            assert (used * limit == limit) == (used == 1)
            checks += 1
    print("budget cases", checks)


if __name__ == "__main__":
    exchanges(2, 3)
    exchanges(3, 2)
    optimization()
    fixed_logs()
    substitution()
    budget()
