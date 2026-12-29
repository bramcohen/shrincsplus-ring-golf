"""Finite checks for ReaderStepFees2752. Run with python3 -I -B."""
from fractions import Fraction
from itertools import product

def check(width, depth, copies, enabled):
    # Each step chooses one of three parts from the previous coordinate.
    # At depth one there is no previous coordinate.
    samples = list(product(range(width), repeat=depth))
    live = [w for w in samples if enabled and w[-1] != width - 1]
    def part(w, i):
        return w[i - 1] % 3 if i else 0
    def hit(w, i):
        return w[i] == 0
    def rate(i):
        return Fraction(1, width - (i == depth - 1))
    for j in range(3):
        total = 0
        paid = 0
        for i in range(depth):
            groups = {}
            for w in live:
                groups.setdefault(w[:i] + w[i + 1:], []).append(w)
            for group in groups.values():
                assert len({part(w, i) for w in group}) == 1
                count = sum(part(w, i) == j and hit(w, i) for w in group)
                fee = sum(rate(i) for w in group if part(w, i) == j)
                assert count == fee
                total += count
                paid += fee
        grid = sum(w in live and part(w, i) == j and hit(w, i)
                   for w in samples for _ in range(copies) for i in range(depth))
        assert grid == copies * total == copies * paid
    if enabled:
        assert sum(hit(live[0], i) for i in range(depth)) == depth

if __name__ == "__main__":
    cases = list(product(range(2, 6), range(1, 5), [0, 1, 6], [False, True]))
    for args in cases:
        check(*args)
    print(f"{len(cases)} cases passed")
