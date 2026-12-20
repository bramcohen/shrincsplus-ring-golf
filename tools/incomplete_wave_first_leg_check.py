"""Check the handoff to cut 32 with early and late labels already fixed."""
from itertools import product


def check():
    cases = 0
    for labels in product(range(8), repeat=5):
        c, x, e, f, y, u, v, w = [
            {i for i, t in enumerate(labels) if t == j} for j in range(8)]
        early = c | x | e
        tail = y | u | v | w
        late = f | (tail - (early | f))
        assert early.isdisjoint(late)
        assert early - c == x | e
        assert c | (x | e) | late == early | late
        for reuse in (set(), u, v, w, u | v | w):
            first = c | reuse
            assert first.isdisjoint(x | e)
            assert first | (x | e) | (late - first) == early | late
            cases += 1
    print(cases, "first transfers checked")


if __name__ == "__main__":
    check()
