"""Rebuild the paid first entry from trimmed unpaid rows and incoming centers."""
from itertools import product


def check():
    count = 0
    for tags in product(range(7), repeat=5):
        k, a, f, b, g, t, unused = [
            {i for i, mark in enumerate(tags) if mark == name} for name in range(7)]
        active = k | a
        full = k | a | f | b | g | t
        assert full == (active | b) | (f | g) | t
        assert full - active - f - b - g == t
        roles = [j + 1 if j in full else 0 for j in range(5)]
        for repairs in [f, g]:
            trim = [v if j in repairs else 0 for j, v in enumerate(roles)]
            assert all(trim[j] == roles[j] for j in repairs)
            assert all(trim[j] == 0 for j in unused)
        count += 1
    print(count, "terminal repair rows checked")


if __name__ == "__main__":
    check()
