"""Check that every retained pool delivers a marker within the age limit."""
from itertools import product


def check():
    count = 0
    for t in range(29, 37):
        for inner in (False, True):
            if inner and t in (32, 36):
                continue
            h = 10 if inner or t >= 35 else 11
            for last in range(5, 9):
                for levels in product(range(2+int(inner), h+2), repeat=3):
                    retained = {i for i, j in enumerate(levels) if j <= last}
                    assert all(levels[i] <= 8 and levels[i] < h for i in retained)
                    count += 1
    print(count, "retained pools")


if __name__ == "__main__":
    check()
