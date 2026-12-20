"""A final intersection retains the avoided failures at every earlier step."""
from itertools import product


def test():
    count = 0
    for a, b, c in product(range(16), repeat=3):
        mask = a & b & c
        for avoid in range(8):
            if mask & avoid == avoid:
                assert all(v & avoid == avoid for v in (a, b, c, a & b))
                count += 1
        assert mask & (mask % 8) == mask % 8
    print(count, "retained intersections")


if __name__ == "__main__":
    test()
