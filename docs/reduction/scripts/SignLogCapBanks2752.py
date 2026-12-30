"""Check separation of the cursor and all 128 directory entries."""


def check():
    for root, lo, hi in ((0x92040, 0xc0000, 0x1000000), (0x101040, 0x104000, 0x800000)):
        assert root+28 < lo-8
        for k in range(128):
            p = hi-512+(k << 2)
            assert lo <= p < hi and lo-8 <= p & ~7
        for p in (lo, hi-32):
            assert p+32 <= 2**32 and root+28 < p
    print("256 head offsets and four extremal records")


if __name__ == "__main__":
    check()
