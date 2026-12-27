"""Finite checks for the two-row comparison. Run with assertions enabled."""

from itertools import permutations, product
from math import prod


def check_quotes():
    # A dark last run keeps the nonlive state at entry to word 8.
    # A nondark last run ending nonlive makes a new word-8 release.
    cases = [(True, 1, 1)]  # Pending, dark.
    for a, i, r, mark in product(range(9), range(4), (1, 2, 4), (False, True)):
        if r == 4 and i == 0 and not mark:  # Available
            continue
        dark = a < 8
        if dark and mark and r == 4:  # regularSend at entry to word 8
            continue
        if not dark and not mark:  # plainAfter marks every new release
            continue
        old = 1 if 4 * a + i + 1 + 11 <= 36 else 8
        warm = 4 if old == 8 and a <= 7 and not (r == 4 and mark) else old
        cases.append((dark, old, warm))

    failures = 0
    for dark, old, warm in cases:
        allowance = (4 if old == 8 else 1) if dark else 8
        assert 0 <= warm <= allowance and 256 * warm <= 2048
        assert (old > allowance) == (dark and old == 8)
        failures += old > allowance
    assert failures
    print("nonlive cases, original quote failures", len(cases), failures)


def placements(n):
    for length in range(n + 1):
        yield from permutations(range(n), length)


def check_images():
    # All pairs of injections into up to four labels. A prefix of the
    # first injection is distinguished and does not write an early ticket.
    layouts = idle = shared = 0
    for n in range(5):
        for front, back in product(placements(n), repeat=2):
            for d in range(len(front) + 1):
                layouts += 1
                early = front[d:]
                picks = product(
                    product((1, 2), repeat=len(early)),
                    product((1, 2), repeat=len(back)),
                )
                palettes = [set() for _ in range(n)]
                for x, z in picks:
                    first = dict(zip(early, x, strict=True))
                    last = dict(zip(back, z, strict=True))
                    for j, palette in enumerate(palettes):
                        palette.add((first.get(j), last.get(j)))
                for j, palette in enumerate(palettes):
                    free = j not in front and j not in back
                    quiet = j not in front[:d] and palette == {(None, None)}
                    assert free == quiet
                    idle += free
                    shared += j in front and j in back
                    if j in front[:d]:
                        assert not free  # Even with two absent tickets.
                    if j in back:
                        assert all(late is not None for _, late in palette)
    assert idle and shared
    print("layouts, idle labels, shared labels", layouts, idle, shared)


def whole_coefficients(rows):
    # Coefficients of each terminal value in the mix of the physical receipt.
    result = [1]
    for i, (mass, tail) in enumerate(rows):
        pad = 12 if i == 0 else 32 + 6 * (len(rows) - i)
        first = max(mass, pad * tail)
        before = result
        result = [0] * (len(before) + 1)
        for j, weight in enumerate(before):
            result[j] += weight * first
            result[j + 1] += weight * tail
    return result


def net_coefficients(fees):
    # Expand over all subsets of true flags before inserting owner masses.
    result = [0] * (len(fees) + 1)
    for bits in product((False, True), repeat=len(fees)):
        term = 1
        for i, (low, high) in enumerate(fees):
            limit = (32 + 6 * (len(fees) - i)) if i else 12
            term *= high if bits[i] else max(low, limit * high)
        result[sum(bits)] += term
    return result


def check_scaling():
    # Integer pairs share the denominator 2048. Include an empty palette,
    # the three idle prices, and a case where padding is active.
    pairs = ((0, 0), (2048, 1), (2048, 4), (2048, 8), (17, 3))
    tests = 0
    for n in range(5):
        for fees in product(pairs, repeat=n):
            coeff = net_coefficients(fees)
            for masses in product((1, 3), repeat=n):
                rows = [(m * a, m * b) for m, (a, b) in zip(masses, fees, strict=True)]
                assert whole_coefficients(rows) == [prod(masses) * v for v in coeff]
                tests += 1
    print("ordered scaling identities, including length zero", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_quotes()
    check_images()
    check_scaling()
