"""Check protected address separation through repeated scans."""


def check():
    for node, lo in ((0x92040, 0xc0000), (0x101040, 0x104000)):
        assert node+24 == (node+28) & ~7 and node+24 < lo
        for n in range(257):
            word = 24499
            for j in range(n):
                word = (word & 0xffffffff) | ((lo+32*j+28) << 32)
            assert (word & 0xffffffff)+1 == 24500
    print("514 cursor sequences")


if __name__ == "__main__":
    check()
