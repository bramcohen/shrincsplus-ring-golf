"""Count all first positions when a block emits no fourth age class."""
from itertools import product


def check():
    count = 0
    for merge in (False, True):
        for k, fresh, sec, x, y in product(range(9), repeat=5):
            a = k+fresh
            if a+sec+x+y > 8 or (merge and x):
                continue
            for e in range(sec+1):
                target = (k, fresh+e, sec-e+x+(y if merge else 0), 0 if merge else y, 0)
                assert sum(target) == a+sec+x+y
                assert sum(target[:2]) == a+e
                assert sum(target[2:]) == sec-e+x+y
                count += 1
    print(count, "early-word targets")


if __name__ == "__main__":
    check()
