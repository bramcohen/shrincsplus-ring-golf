"""Check the joined and unvisited alternative when no direct owner qualifies."""
from itertools import product


def check():
    count = 0
    for states in product(range(8), repeat=4):
        visited = any(x & 1 for x in states)
        good = any(x & 2 and x & 4 for x in states)
        for joined in (False, True):
            if not (joined or good):
                continue
            if not any((x & 1) or (x & 2 and x & 4) for x in states):
                assert joined and not visited
                count += 1
    print(count, "joined and unvisited cases")


if __name__ == "__main__":
    check()
