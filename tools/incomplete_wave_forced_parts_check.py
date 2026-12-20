"""Split active labels before subtracting the first unpaid word."""
from itertools import product


def check():
    count = 0
    for cells in product(range(7), repeat=5):
        _, centers, first, a, second, b, guard = [
            {i for i, c in enumerate(cells) if c == name} for name in range(7)]
        active = centers | first
        s = active | second | a | b | guard
        stock = s - centers
        assert stock - first == s - active
        for part in (first, a, second, b):
            assert part <= stock
            stock -= part
        assert stock == guard
        count += 1
    print(count, "forced word partitions checked")


if __name__ == "__main__":
    check()
