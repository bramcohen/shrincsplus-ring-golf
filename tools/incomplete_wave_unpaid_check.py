"""Compare paid and unpaid ownership at the first terminal word."""
from itertools import product


def check():
    cases = 0
    for cells in product(range(6), repeat=5):
        k, x, a, y, b, g = [{i for i, c in enumerate(cells) if c == j} for j in range(6)]
        s = k | x | a | y | b | g
        for mask in range(32):
            alive = {i for i in range(5) if mask >> i & 1}
            paid = (k | x) & alive, s - (k | x) - a
            unpaid = (k | x) & alive, (s - k) - x - a
            assert paid == unpaid and unpaid[1] - y - b == g
            assert (unpaid[0] | y) & alive == (k | x | y) & alive
            cases += 1
    print(cases, "terminal ownership and survival cases checked")


if __name__ == "__main__":
    check()
