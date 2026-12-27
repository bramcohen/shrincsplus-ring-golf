"""Finite checks for the two projections in PlayerPath. Python 3.11+."""

from fractions import Fraction
from itertools import product


def require(value):
    if not value:
        raise ArithmeticError("player-path identity failed")


def prices():
    f = Fraction(1, 2**128)
    c = (Fraction(256, 131) + Fraction(1, 2**51)) * f
    require(0 < f < c < 1)
    # Check the two rows on either side of the change to a fresh input.
    v = Fraction((2**64 + 134) // 135, 2**185)
    bound = Fraction(1, 135 * 2**121) + Fraction(1, 2**185)
    require(0 < v <= bound)
    decay = 1 - (c - f)
    for k, fee, hit in ((1, f, 0), (1, f, bound)):
        require(0 <= fee <= k * f and 0 <= hit <= 1)
        require(fee + hit <= k * f + 1 - decay**k)
        for w in (0, 1):
            require(fee + w * hit <= f + w * (c - f))
    print("seed fee / f", f / f, "unused single-step rate / f", (c - f) / f)


def prefixes(n, length):
    """Count a union on two independent coordinates of size n.

    A and B are different observations of the same second coordinate.
    A blank is an action with no projection. Repetitions are intentional.
    """
    pairs = tuple(product(range(n), repeat=2))
    symbols = [None] + list(product("LAB", range(n)))
    cases = 0
    shared = 0
    for word in product(symbols, repeat=length):
        low, high, a, b = set(), set(), set(), set()
        covered = set()
        fees = 0
        for obs in word:
            if obs is None:
                continue
            family, value = obs
            side = int(family != "L")
            before = len(covered)
            covered.update(pair for pair in pairs if pair[side] == value)
            require(len(covered) - before <= n)
            (low if side == 0 else high).add(value)
            if family == "A":
                a.add(value)
            if family == "B":
                b.add(value)
            fees += 1
        require(high == a | b)
        shared += bool(a & b)
        missed = (n - len(low)) * (n - len(high))
        require(len(covered) == n**2 - missed)
        require(len(covered) <= n * (len(low) + len(high)) <= n * fees)
        cases += 1
    return cases, shared


def first_boundary():
    """An earlier stop can depend on both coordinates, even inside a tie."""
    pairs = tuple(product(range(2), repeat=2))
    # A boundary is the first place at which the replies may differ.
    # After it pessimistically count every continuation as positive.
    cases = 0
    for data in product(range(2), repeat=3):
        slots = tuple(zip((0, 1, 1), data))
        first = [next((j for j, (s, v) in enumerate(slots) if x[s] == v), 3)
                 for x in pairs]
        misses = (2 - len(set(data[:1]))) * (2 - len(set(data[1:])))
        for stops in product(range(4), repeat=len(pairs)):
            # An equal boundary still exposes the current command.
            early = sum(j < 3 and j <= stop for j, stop in zip(first, stops))
            prior = sum(stop < j for j, stop in zip(first, stops))
            require(early <= len(pairs) - misses)
            any_event = sum(j < 3 or stop < 3 for j, stop in zip(first, stops))
            require(any_event == early + prior)
            # If every reply agrees up to the end there is no remaining term.
            if min(stops) == 3:
                require(prior == 0 and early == len(pairs) - misses)
            cases += 1
    return cases


if __name__ == "__main__":
    prices()
    counts = [prefixes(3, length) for length in range(6)]
    print("lists", sum(c for c, _ in counts),
          "including both high families at the same value", sum(s for _, s in counts))
    print("boundary cases", first_boundary())
