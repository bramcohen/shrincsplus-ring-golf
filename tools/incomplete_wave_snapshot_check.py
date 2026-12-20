"""Relative positions use one canonical residue at either observation time."""
from itertools import product


def check():
    count = 0
    for lag, target, helper in product((0, 4), range(2049), (0, 1, 1024, 2048)):
        offset = (helper - (target << lag)) % 2049
        assert 0 <= offset < 2049 and (offset + (target << lag)) % 2049 == helper
        for bit in (0, 1):
            step = ((2 * helper + bit) - (target << (lag + 1))) % 2049
            assert step == (2 * offset + bit) % 2049
        count += 1
    print(count, "relative helper positions checked")


if __name__ == "__main__":
    check()
