"""Compare the occupied-site inequality and actual stocks in both windows."""
from itertools import product


def check():
    count = 0
    for inner in (False, True):
        first = 2+int(inner)
        for i in range(1, 5-int(inner)):
            for t in (28+i, 32+i):
                scale = 2 if t <= 34 and not inner else 1
                for levels in product(range(first, 12), repeat=3):
                    used = [j for j in levels if 1024*scale//2**j <= scale*2**i]
                    left = [j for j in levels if j not in used]
                    b = len(used)
                    last = 7 if inner else (8 if t <= 34 else min(7, 9-i+2))
                    grant = 512//2**last
                    raw = sum(1024*scale//2**j for j in levels)
                    available = sum((1024//2**j-grant)*left.count(j)
                                    for j in range(first, last+1))
                    assert raw//scale-3*grant-b*max(0, 2**i-grant) <= available
                    count += 1
    print(count, "physical stock comparisons")


if __name__ == "__main__":
    check()
