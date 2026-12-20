"""Check the summed grant for a mix of used and available helpers."""
from itertools import product


def check():
    count = 0
    for last, slot in product(range(5, 9), range(1, 5)):
        grant = 512//2**last
        for levels in product(range(4, 12), repeat=3):
            excluded = [j for j in levels if 1024//2**j <= 2**slot]
            available = [j for j in levels if 1024//2**j > 2**slot]
            raw = sum(2048//2**j for j in levels)
            budget = (len(levels)*grant + len(excluded)*max(0, 2**slot-grant)
                      + sum(max(0, 1024//2**j-grant) for j in available if j <= last))
            assert raw <= 2*budget
            count += 1
    print(count, "exclusion budgets")


if __name__ == "__main__":
    check()
