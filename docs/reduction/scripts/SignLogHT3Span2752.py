"""Check separation from the ports, frame writes and caller slots."""


def check():
    region = range(0x70010, 0x710e0)
    assert len(region) == 4304
    writes = {0x92000+64*512, 0x92000+64*256+24, 0xb2000, 0xb2008}
    for q in region:
        assert 0x2060 <= q < 0x92040 and q not in writes
    print(len(region), "protected byte addresses")


if __name__ == "__main__":
    check()
