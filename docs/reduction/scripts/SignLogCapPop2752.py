"""Check callback boundaries and cursor separation at both record ranges."""


def check():
    window = range(0x3C18, 0x3C54, 4)
    stops = {0x8CE8, 0x136C}
    for base in (0x3D20, 0x4834, 0x5338):
        stops.update((base, base+55*4))
    assert len(window) == 15 and stops.isdisjoint(window)
    for lower, upper in ((0xC0000, 0x1000000), (0x104000, 0x800000), (8, 2**32)):
        for p in (lower, upper-32):
            for cur in (0, lower-4):
                assert (cur & ~7) not in (p, p+8) and cur != p+28
                assert 0 < p+28 == (p+28) % 2**32
    print("8 stops and 12 address cases")


if __name__ == "__main__":
    check()
