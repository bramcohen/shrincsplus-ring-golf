"""Check that the early and late sets partition all chosen names."""
from itertools import product


def check():
    count = 0
    for row in product(range(5), repeat=6):
        picked = {i for i, x in enumerate(row) if x}
        e1, f1, e2, f2 = ({i for i, x in enumerate(row) if x == k} for k in range(1, 5))
        early, late = e1 | e2, f1 | f2
        assert picked == early | late and early.isdisjoint(late)
        assert early-e1 == e2 and late-f1 == f2
        assert len(e1 | f1) == len(e1)+len(f1)
        count += 1
    print(count, "repair partitions")


if __name__ == "__main__":
    check()
