"""Check that the continuation size is independent of the current repair."""
from itertools import product


def check():
    count = 0
    for values in product(range(7), repeat=5):
        k, v, e, f, y, rv, rf = [{i for i, t in enumerate(values) if t == j} for j in range(7)]
        owners = k | v | rv
        names = e | f | rf
        s = k | rv | rf | y
        late = s - k
        assert len(late) == len(s) - len(k)
        assert late - (owners | names) == s - (owners | names)
        assert (late & names) == rf and (late & owners) == rv
        assert (owners | names | late) == (owners | names | s)
        count += 1
    print(count, "last transfers checked")


if __name__ == "__main__":
    check()
