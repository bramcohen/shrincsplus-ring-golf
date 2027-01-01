"""Check the lower cursor and protected record interval."""


def check():
    cursor = (0x92040+28) & ~7
    assert cursor == 0x92058 and 0x420b0 <= cursor < 0xb2010
    assert max(4320, 4328+8*3, 0x18f0) < cursor
    for p in (0xc0000, 0x1000000-32):
        assert p >= 0xb2070+8 and p+32 <= 2**32
        assert (p+28) & ~7 == p+24
    print("lower cursor and record extremes")


if __name__ == "__main__":
    check()
