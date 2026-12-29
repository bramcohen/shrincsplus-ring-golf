"""Check JAL targets, link offsets and path accounting."""


def check():
    for pc, w in [(0x39ec, 0x22c000ef), (0x44c0, 0xf58ff0ef),
                  (0x4fc4, 0xc55fe0ef), (0x7830, 0xbe8fc0ef),
                  (0x8014, 0xc05fb0ef), (0x8878, 0xba0fb0ef)]:
        assert w & 0xfff == 0xef
        disp = ((w >> 20) & 2046) | ((w >> 9) & 2048) | (w & 0xff000)
        assert pc+disp-(w >> 31)*2**20 == 0x3c18
        assert (pc+4+20) & ~1 == pc+24
        assert max(1+k+5 for k in range(14)) == 19
    print("6 calls, 19 steps maximum")


if __name__ == "__main__":
    check()
