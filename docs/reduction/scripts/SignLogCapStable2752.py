"""Check the cursor/step split for every root address."""


def check():
    for root, first, last in [(0x92040, 0xc0000, 0xffffe0),
                              (0x101040, 0x104000, 0x7fffe0)]:
        assert ((root+28) & ~7) == root+24
        assert root+16 != root+24 < root+64 < first
        for p in (first, last):
            for step in (0, 1, 24498, 24499):
                stored = step | ((p+28) << 32)
                assert stored >> 32 == p+28
                assert stored & 0xffffffff == step
    print("16 split-word cases")


if __name__ == "__main__":
    check()
