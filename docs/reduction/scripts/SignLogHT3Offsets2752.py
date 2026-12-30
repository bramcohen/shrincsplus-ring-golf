"""Check HT3 initial list intervals against the launch constants."""
from collections import Counter


def check():
    caps = [(4, 7183), (8, 1492), (16, 543), (32, 263), (64, 180),
            (128, 144), (206, 140), (256, 14), (412, 13), (824, 5)]
    p = 0xc0000
    starts = {}
    for j in range(2, 824):
        starts[j] = p
        n = next(c for stop, c in caps if j < stop)
        assert p % 8 == 0 and 0x9ee00 <= p < p+32*n <= p+72*n <= 0xff6000
        p += 72*n
    assert (starts[512], starts[513]) == (0x4bbb50, 0x4bbcb8)
    assert p == 0x4d7210
    print(hex(p), Counter(a % 32 for a in starts.values()))


if __name__ == "__main__":
    check()
