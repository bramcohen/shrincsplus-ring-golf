"""Check the addresses required by the two callback frame laws."""


def check():
    for root in (0x92040, 0x101040):
        for q in (root+16, root+24, root+64, root+128):
            if root == 0x92040:
                assert 0x92000 <= q < 0xb2010
            else:
                assert q >= 0x100070
            assert q >= 0x420b0 and q not in (0x18f8, 0x2008)
    print("8 saved control addresses")


if __name__ == "__main__":
    check()
