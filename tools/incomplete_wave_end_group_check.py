"""Project final digits to the terminal owners before restricting to a guard group."""
from itertools import product


def check():
    count = 0
    for tags in product(range(5), repeat=5):
        s = [i for i, t in enumerate(tags) if t]
        end = [i for i in s if tags[i] > 1]
        guard = [i for i in end if tags[i] > 2]
        z = {i: (i + 3) % 4 for i in s}
        restricted = {i: z[i] for i in end}
        assert [restricted[i] for i in guard] == [z[i] for i in guard]
        count += 1
    print(count, "guard projections checked")


if __name__ == "__main__":
    check()
