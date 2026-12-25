"""Check both sides of the five-owner block comparison using exact fractions."""
import re
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

P = 2049
A = Q(1, 1024)


def children(site):
    return ((2 * site) % P, (2 * site + 1) % P)


def possibilities(site):
    # A true result allows either a visit or a send at arbitrary rank.
    return site == 0 or 1 in children(site)


def trajectory(site, bits):
    xs = [site]
    for b in bits:
        xs.append(children(xs[-1])[b])
    return xs


def off_sites(departure, date):
    return range(1 << (date - departure - 1), 1 << (date - departure))


def prior(departure):
    for date in range(departure + 1, 12):
        assert not any(map(possibilities, off_sites(departure, date)))


def middle_pairs():
    src = Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean"
    data = int(re.search(r"def middle : Nat := 0x([0-9a-fA-F]+)", src.read_text())[1], 16)
    digits = Counter(((data >> (16 * i + 4)) & 15, (data >> (16 * i + 8)) & 15)
                     for i in range(1445))
    assert all(max(x) <= 8 for x in digits)
    good = sum(c * d for (s, t), c in digits.items() for (u, v), d in digits.items()
               if u >= s and v >= t)
    assert good == 551783
    return Q(good, 1445**2)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the block comparison")
    for d in (1, 2, 11):
        prior(d)
    assert off_sites(2, 13) == off_sites(1, 12) == range(1024, 2048)
    assert not any(map(possibilities, off_sites(2, 12)))
    assert all(not possibilities(z) and z not in (1025, 1026)
               for t in range(12, 16) for z in off_sites(11, t))

    # Off-center parents of the two sibling children for the zero target.
    for bit in (0, 1):
        assert [x for x in range(P) if x != 1 and 2 + bit in children(x)] == [1025 + bit]
    first = off_sites(2, 13)
    next_sites = [y for z in first for y in children(z)]
    assert sum(map(possibilities, first)) == 1
    assert sum(map(possibilities, next_sites)) == 2
    assert all(not possibilities(y) for z in (1025, 1026) for y in children(z))
    assert all(v not in (1025, 1026) for z in (1025, 1026)
               for y in children(z) for v in children(y))
    for z in (1025, 1026):
        assert Q(sum(children(y).count(z) for y in next_sites), 4096) <= A
    assert 1 in children(1025) and children(1025)[0] == 1
    assert trajectory(1024, [1, 0, 1]) == [1024, 0, 0, 1]
    assert trajectory(1024, [1, 0, 0, 1]) == [1024, 0, 0, 0, 1]

    # The particular site orders on the first three labels are disjoint.
    event_lower = 6 * A**3 / 32
    cold = Q(5 * 4, 2048**2)
    warm = cold / 4
    assert all((v * 2**30).denominator == 1 for v in (cold, warm))
    same_upper = (cold + warm) * (12 * A**2 + cold) + 3 * cold * warm
    assert (same_upper, event_lower) == (125 * A**4, 192 * A**4)
    print("same history, in units of a^4", same_upper / A**4, event_lower / A**4)

    # Under a different off-center history, direct visits and two rank tests suffice.
    event_upper = 12 * A**2 * (2 * A + 2 * A**2)
    other_lower = 20 * A**2 * (1 - 2 * A)**3 * middle_pairs() / 32
    assert event_upper < Q(24, 1000) * A**2 < Q(16, 100) * A**2 < other_lower
    print("alternative history, in units of a^2", event_upper / A**2, other_lower / A**2)


if __name__ == "__main__":
    main()
