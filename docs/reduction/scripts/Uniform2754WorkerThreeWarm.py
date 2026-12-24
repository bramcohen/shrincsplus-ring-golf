"""Check the released-status arithmetic in the warm note with integer operations."""

from itertools import product


def available(i, r, marked):
    return r != 4 or i != 0 or marked


def units(s, a, r, marked):
    if s + 11 <= 36:
        return 1, 1
    if a <= 7 and not (r == 4 and marked):
        return 8, 4
    return 8, 8


def check_releases():
    changed = before = count = pins = 0
    for a, i, r, marked in product(range(9), range(4), (1, 2, 4), (False, True)):
        if not available(i, r, marked):
            continue
        count += 1
        s = 4 * a + i + 1
        old, warm = units(s, a, r, marked)
        assert 0 < warm <= old
        if old != warm:
            changed += 1
            before += a < 7
            assert (old, warm) == (8, 4)
        prepaid = 1 if marked else r
        for t in range(36, 45):
            age = t - s
            if age < 8 or (a <= 7 and r <= 2 and age < 9):
                continue
            span = 1 << age
            ceiling = (span + 2048) // 2049
            assert ceiling * 2048 <= warm * prepaid * span
            pins += 1
    assert (count, changed, before) == (207, 34, 15)
    assert pins == 1633
    print("available releases, changed, changed before word 7", count, changed, before)
    print("pin inequalities at admissible ages", pins)


def frontier_bound(last_release):
    # Bound the absolute difference of two reach offsets by 2**n - 1.
    largest = 0
    for s, n in product(range(1, last_release + 1), range(9)):
        age = 36 + n - s
        if age >= 9:
            continue
        gap = 3 * (1 << age) - 1
        largest = max(largest, gap + (1 << n) - 1)
    return largest


def check_frontier():
    general = frontier_bound(36)
    affected = frontier_bound(32)
    assert (general, affected) == (1022, 782)
    assert general < 1024 and affected < 1024
    print(
        "gap bounds before age nine for releases through 36 and 32", general, affected
    )


def check_idle():
    # Status released 6 1 1 false, with both runs dark and empty charts.
    old, warm = units(26, 6, 1, False)
    fee = 4 if old == 8 else 1
    # In 1/2048 units, the first components are 2048 on each side.
    assert 0 <= warm <= fee < old and 256 * old <= 2048
    print(
        "installed charge, revised charge, allowance in units of 1/2048", old, warm, fee
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    check_releases()
    check_frontier()
    check_idle()
