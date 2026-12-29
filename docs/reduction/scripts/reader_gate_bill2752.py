"""Finite examples of the reader tape exchange and input bill at 2752."""

from fractions import Fraction as F
from itertools import product


def address(prefix, past):
    """A skipped position, a repeat and a branch on the earlier tape."""
    i = len(past)
    root = (prefix[0] + 2 * prefix[1]) % 3
    if i == 0:
        return root
    if i == 1:
        return None
    if i == 2:
        return (root + 1 + (prefix[2] ^ past[0])) % 3
    if i == 3:
        return root
    return (prefix[3] + past[0] + past[2]) % 3


def exchange(prefix, table, tape, reverse=False):
    """Recover the original tape left to right in the inverse direction."""
    words, dest, seen = list(tape), list(table), set()
    for i in range(len(tape)):
        past = words[:i] if reverse else tape[:i]
        q = address(prefix, past)
        if q is not None and q not in seen:
            words[i], dest[q] = dest[q], words[i]
            seen.add(q)
    return tuple(dest), tuple(words)


def check_exchange():
    total = 0
    for prefix in product(range(2), repeat=4):
        outputs = set()
        for table in product(range(2), repeat=3):
            for tape in product(range(2), repeat=5):
                z = exchange(prefix, table, tape)
                assert exchange(prefix, *z, reverse=True) == (table, tape)
                assert z[1][1] == tape[1] and z[1][3] == tape[3]
                outputs.add(z)
                total += 1
        assert len(outputs) == 2**8
    return total


def check_bill():
    floor = F(1, 2**128)
    m = F((2**64 + 130) // 131, 2**185)
    gamma = m / (1 - 24 * m)
    inflated = (1 + F(1, 2**60)) * gamma
    assert (1 + 119808 * floor) * gamma <= inflated
    prices = {
        1: inflated, 2: m, 6: floor, 7: floor,
        8: F(1, 135 * 2**121) + F(1, 2**185),
        9: F(1, 131 * 2**121) + F(1, 2**185),
        10: F(1, 131 * 2**121 - 33),
    }
    total = 0
    for row, active in product(range(14), range(2)):
        charge = active * prices.get(row, 0)
        low = charge if row in {2, 7, 8} else 0
        middle = active and row == 1
        high = charge if row in {9, 10} else 0
        seed_or_pad = active and row == 6
        assert charge == low + middle * inflated + high + seed_or_pad * floor
        assert (low != 0) + middle + (high != 0) == bool(charge and not seed_or_pad)
        total += 1
    return total


def check_tests():
    # An unavailable quarter operand is tested before a later one.
    # At a middle half call, an excluded operand is ineligible.
    total = 0
    for left, right, excl_l, excl_r, eq_l, eq_r in product(range(2), repeat=6):
        for middle in (False, True):
            elig_l = left and not (middle and excl_l)
            elig_r = right and not (middle and excl_r)
            hit = (elig_l and eq_l) or (not elig_l and elig_r and eq_r)
            selected = next((j for j in range(2) if (left, right)[j]
                             and (not middle or not (excl_l, excl_r)[j])), None)
            assert bool(elig_l or elig_r) == (selected is not None)
            assert bool(hit) == (selected is not None and bool((eq_l, eq_r)[selected]))
            total += 1
    return total


if __name__ == "__main__":
    print(check_exchange(), "exchanges,", check_bill(), "rows,", check_tests(), "first tests")
