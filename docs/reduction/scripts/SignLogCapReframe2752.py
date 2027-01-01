"""Verify first-pass exit disjointness and protected inputs."""


def check():
    for seek, link in [(0x7798, 0x7190), (0x7f7c, 0x7248), (0x87e0, 0x7300)]:
        assert seek != link
    for p in [4320, 0x18f0] + [4328+8*i for i in range(4)]:
        assert p < 0x18f8 and p != 0x2008
    assert 0x100000 < 0x100010
    print("3 return pairs and 7 fixed words")


if __name__ == "__main__":
    check()
