"""Check disjoint choices and continuation in the optional inner branch."""
from itertools import product


def check():
    count = 0
    for good, first, needs_inner in product((False, True), repeat=3):
        for a, b in product(range(4), repeat=2):
            outer = set(range(a))
            inner = set(range(2, 2+b))
            active = good and first and needs_inner
            draws = [(x, y) for x in outer for y in (inner-{x} if active else {None})]
            assert all(x != y for x, y in draws)
            if active:
                assert len(draws) == a*b-len(outer & inner)
            else:
                assert len(draws) == a
            count += 1
    print(count, "optional inner selections")


if __name__ == "__main__":
    check()
