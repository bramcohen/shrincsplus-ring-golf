"""Project failures to active labels and verify the flag using fresh arrivals."""
from itertools import product


def check():
    count = 0
    choices = [(None, 15), (-1, 0), (-1, 14)]
    choices += [(i, 15 ^ (1 << i)) for i in range(4)] + [(i, 15) for i in range(4)]
    for row in product(choices, repeat=4):
        full, active, fresh = 15, 15, set()
        for lag, failed in row:
            full &= failed
            if lag is not None:
                active &= failed
                if lag >= 0:
                    fresh.add(lag)
        assert full == active
        good = all(not ((active % 8)*2 >> j & 1) for j in fresh)
        if good:
            assert all(i+1 not in fresh for i in range(3) if full >> i & 1)
        count += 1
    print(count, "run projections")


if __name__ == "__main__":
    check()
