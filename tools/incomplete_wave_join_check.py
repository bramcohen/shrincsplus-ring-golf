"""Verify the physical handoff with a separate next early repair pool."""
from itertools import product


def check():
    count = 0
    for codes in product(range(8), repeat=4):
        previous = {a for a, c in enumerate(codes) if c in (1, 2, 6)}
        live = {a for a, c in enumerate(codes) if c == 2}
        repairs = {a for a, c in enumerate(codes) if c in (3, 7)}
        next_fresh = {a for a, c in enumerate(codes) if c == 4}
        next_early = {a for a, c in enumerate(codes) if c == 5}
        late = {a for a, c in enumerate(codes) if c in (0, 6, 7)}
        assert (previous | repairs).isdisjoint(next_fresh | next_early)
        assert (live | next_fresh | next_early).isdisjoint(late)
        assert (previous & late) <= previous-live
        count += 1
    print(count, "two-word transfers")


if __name__ == "__main__":
    check()
