"""Finite parts of the refined mark and fresh ticket arguments. Python 3.11+."""
from collections import Counter
from functools import cache
from itertools import product
from math import comb

import Uniform2754ChainFootprintDue as due

TAGS = range(4)
BADGES = (1, 2, 4)
SIZES = range(29)


def erase(t):
    return 2 if t == 3 else t


def trim(t, color):
    return 1 if (t, color) == (3, 2) else color


def admitted(t, n, high, mid):
    """High and mid are counts of actual badges 4 and 2 after any deletions."""
    return (0 <= high <= 1 and 0 <= mid <= 1 and high + mid <= n
            and (n > 0 or t == 0)
            and (not high or t in (2, 3)) and (not mid or t in (1, 2)))


def enter(age, side, color):
    if age == 2:
        return 2 * color if side or color == 4 else 0
    if age == 3:
        return 2 if side else 2 * color
    raise ValueError(age)


def palette(t, n):
    # Paint on the erased window, then change the two factor only.
    u = min(erase(t), n)
    o = int(erase(t) == 2)
    assert 0 <= o <= u <= n
    colors = [4] * o + [2] * (u - o) + [1] * (n - u)
    return tuple(trim(t, c) for c in colors)


def transitions():
    split = carried = extra = 0
    # Suppress the common non-radius factors. A failed pick-band equality
    # sets both raw weights and the physical weight to zero.
    for mask in range(16):
        outer = mask.bit_count()
        for sends in range(29 - outer):
            t = (2 if sends else 3) if mask else int(bool(sends))
            assert erase(t) == (2 if mask else int(bool(sends)))
            assert admitted(t, outer + sends, int(bool(mask)), int(bool(sends)))
            for matches in (0, 1):
                full = matches * 4**outer * 2**sends
                narrow = 0 if sends else full
                marked = matches * 4**max(0, outer - 1) * 2**max(0, sends - 1)
                # Coefficients of the four independent continuation values times eight.
                got = ([0, 0, full - narrow, 2 * narrow] if mask
                       else [8 * narrow, 4 * (full - narrow), 0, 0])
                assert got == [8 * marked * (t == i) for i in TAGS]
                # In matrix, v=0 suppresses sends. Remove 4^outer before
                # applying the C++ normalization per selected inner seat.
                y0, y1 = (q // 4**outer for q in (narrow, full))
                f = 4**max(0, outer - 1)
                cpp = ([0, 0, 4 * f * (y1 - y0), 8 * f * y0] if mask
                       else [8 * y0, 4 * (y1 - y0), 0, 0])
                assert cpp == got
                if mask:
                    assert got[2] + got[3] == full + narrow
                split += 1

    for t, n in product(TAGS, SIZES):
        if not n and t:
            continue
        proxy = palette(t, n)
        assert [2 * c for c in proxy] == due.cohort(t, n)
        for high, mid in product((0, 1), repeat=2):
            if not admitted(t, n, high, mid):
                continue
            actual = [4] * high + [2] * mid + [1] * (n - high - mid)
            assert all(x <= y for x, y in zip(actual, proxy, strict=True))
            # Delete any subset of the age-two cohort, then allow arbitrary
            # slack up to the old size in the new age-three upper count.
            for h, m, plain in product(range(high + 1), range(mid + 1), range(n - high - mid + 1)):
                for rem in range(h + m + plain, n + 1):
                    new = t if rem else 0
                    assert erase(new) == (erase(t) if rem else 0)
                    assert admitted(new, rem, h, m)
                    carried += 1
        # Padded positions represent older names, charged at most two units
        # on either side of a word. No restriction on their historic badges.
        for real in range(n + 1):
            assert all(enter(3, side, c) >= 2 for c in proxy[real:] for side in (0, 1))
            extra += n - real

    for t, age, side in product(TAGS, (2, 3), (0, 1)):
        values = [enter(age, side, trim(t, i)) for i in range(1, 5)]
        assert values == sorted(values) and values[0] == enter(age, side, 1)
        for badge, color in product(BADGES, repeat=2):
            if badge > color or (t == 3 and badge == 2):
                continue
            assert badge == trim(t, badge) <= trim(t, color)
            assert enter(age, side, badge) <= values[color - 1]
    assert (split, carried, extra) == (864, 68209, 16240)
    print("Raw split cases", split, "shift and slack cases", carried, "padded positions", extra)


@cache
def assignments(rates):
    """One variable per early activation, late activation and common ticket."""
    if not rates:
        return Counter({(0, 0, 0): 1})
    rate = rates[-1]
    prior = assignments(rates[:-1])
    out = prior.copy()
    for (e, l, j), mass in prior.items():
        if e + l < 8:
            if rate == 8:
                out[e + 1, l, j] += rate * mass
            out[e, l + 1, j] += rate * mass
        out[e, l, j + 1] += rate * mass
    return out


def release_six():
    coefficients = bounds = 0
    for t, n in product(TAGS, SIZES):
        if not n and t:
            continue
        gen = Counter()
        for (full, late, j), v in due.generated6(t, n).items():
            # A full entrant can take either half of the final word.
            for e in range(full + 1):
                gen[e, late + full - e, j] += comb(full, e) * v
        assert assignments(tuple(2 * c for c in palette(t, n))) == gen
        coefficients += len(gen)
        for high, mid in product((0, 1), repeat=2):
            if admitted(t, n, high, mid):
                actual = (8,) * high + (4,) * mid + (2,) * (n - high - mid)
                row = assignments(actual)
                assert row <= gen
                bounds += len(row)
    # Without the mark exclusion, the erased shape would admit this case.
    assert assignments((8, 4))[0, 0, 1] == 12
    assert assignments((8, 2))[0, 0, 1] == 10
    assert (coefficients, bounds) == (16857, 34143)
    print("Word-six expanded lanes", coefficients, "dominated coefficients", bounds)


def shapes():
    # Slot events for every valid plain run and both bits of each muted form.
    yield "dark", 1, "...."
    for j in range(5):
        yield "initial", 1, ("f" * j + "d....")[:4]
    for i in range(4):
        for j in range(i + 1, 5):
            yield "joins", 1, ("." * i + "e" + "f" * (j - i - 1) + "d....")[:4]
        yield "visit", 1, "." * i + "v" + "." * (3 - i)
        yield "send", 2, "." * i + "s" + "." * (3 - i)
        for outer, _ in product((False, True), repeat=2):
            yield "muted", 4 if outer else 1, "." * i + "v" + "." * (3 - i)


def minimum(rad):
    return {1: 10, 2: 9, 4: 8}[rad]


def charge(rad, lo, hi):
    return 0 if hi < minimum(rad) else 2**max(0, 11 - max(lo, minimum(rad)))


def fresh():
    released = {2: set(), 4: set()}
    for kind, rad, events in shapes():
        assert (rad == 2) == (kind == "send")
        if kind == "dark":
            assert events == "...."
            continue  # With a dark final run this owner is common.
        live = events[-1] in "ef"
        if rad in (2, 4):
            assert not live  # mustExit
        if live:
            continue  # The final run cannot be dark.
        i = max(k for k, event in enumerate(events) if event != ".")
        assert 0 <= i < 4
        for marked in (True, False):
            if rad == 4 and i == 0 and not marked:
                continue  # Available
            for w in (2, 4):
                if w == 2 and kind == "muted":
                    continue  # No assigned role when the required mask is empty.
                assert minimum(w) <= minimum(rad)
                released[w].add((i, rad, marked))

    checks = 0
    for w, statuses in released.items():
        for i, rad, marked in sorted(statuses):
            prepaid = 1 if marked else rad
            for d, j in product(range(4), range(9)):
                age = 4 * 8 + d + 1 + j - (4 * 7 + i + 1)
                lo, hi = 1 + d + j, 4 + d + j
                assert lo <= age <= hi
                assert charge(rad, age, age) <= prepaid * charge(w, lo, hi)
                # Translate slotUnits into the fresh weights of the late menu.
                t = 33 + d
                need = 9 if w == 2 else 8
                weight = 0 if t + j - 29 < need else 1 << max(0, 11 - max(need, t + j - 32))
                assert weight == charge(w, lo, hi)
                checks += 1
    assert len(released[2]) == 16 and len(released[4]) == 23
    assert checks == 1404
    # A radius-four marked release at i=0, d=0, j=4 reaches age eight.
    assert charge(4, 8, 8) == 8 > charge(2, 5, 8) == 0
    print("Fresh statuses by radius", {w: len(a) for w, a in released.items()},
          "ticket inequalities", checks)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the audit assertions execute.")
    transitions()
    release_six()
    fresh()
