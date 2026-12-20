"""Only columns starting at the cut are needed for the mask record."""
from itertools import product


def record(x, y, cut):
    return (tuple(a > b for a, b in zip(x[cut//4:], y[cut//4:])), x[-1], y[-1])


def test():
    count = 0
    for cut in (28, 32):
        for start in product(range(2), repeat=2):
            for end in product(range(2), repeat=2*(12-cut//4)):
                x, y = end[::2], end[1::2]
                v = record((0,)*(cut//4)+x, (0,)*(cut//4)+y, cut)
                assert record((start[0],)*(cut//4)+x, (start[1],)*(cut//4)+y, cut) == v
                count += 1
    print(count, "retained pairs")


if __name__ == "__main__":
    test()
