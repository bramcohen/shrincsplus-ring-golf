"""Check the clipped interval length and class of every contributing marker."""
from collections import Counter


def check():
    count = 0
    for inner, h in [(False, 10), (False, 11), (True, 10)]:
        low, high = (512, 768) if inner else (0, 512)
        scale = 2**(h-10)
        classes = Counter()
        for i in range(h):
            for x in range(2**i+1):
                a = max(scale*low, (2*x-1)*2**(h-i-1))
                b = min(scale*high, (2*x+1)*2**(h-i-1))
                if a >= b:
                    continue
                if i <= int(inner):
                    assert x == int(inner)
                    continue
                assert low*2**i <= x*1024 <= high*2**i
                edge = x*1024 in (low*2**i, high*2**i)
                j = i+int(edge)
                assert j >= 2+int(inner)
                assert (b-a)*2**j == scale*1024
                classes[j] += 1
                count += 1
        for j in range(2+int(inner), h):
            assert classes[j] == 1+2**(j-1-int(inner))
    print(count, "clipped marker positions")


if __name__ == "__main__":
    check()
