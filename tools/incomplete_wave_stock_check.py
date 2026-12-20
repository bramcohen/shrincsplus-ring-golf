"""Check labeled selection when a class is filled only up to residual demand."""
from itertools import product


def check():
    count = 0
    for stock in product(range(4), repeat=4):
        widths = [15, 7, 3, 1]
        for need in range(sum(n*w for n, w in zip(stock, widths))+1):
            available, left = set(range(sum(stock))), need
            start = 0
            for a, w in zip(stock, widths):
                names = set(range(start, start+a))
                take = min(a, (left+w-1)//w)
                used = set(sorted(names)[:take])
                assert used <= available
                available -= used
                left = max(0, left-w*take)
                start += a
            assert left == 0
            count += 1
    print(count, "feasible labeled stocks")


if __name__ == "__main__":
    check()
