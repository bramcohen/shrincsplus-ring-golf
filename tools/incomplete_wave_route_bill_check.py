"""Group routes by active repair roles and erase off-repair role data."""
from itertools import product


def check():
    count = 0
    for mask in range(16):
        trimmed = {}
        for data in product(range(3), repeat=4):
            key = tuple(d for j, d in enumerate(data) if mask >> j & 1)
            value = tuple(d if mask >> j & 1 else 0 for j, d in enumerate(data))
            assert trimmed.setdefault(key, value) == value
            count += 1
        assert len(trimmed) == 3 ** mask.bit_count()
    print(count, "route agreement checks passed")


if __name__ == "__main__":
    check()
