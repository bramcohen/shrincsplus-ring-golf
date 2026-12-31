"""Exhaust the owner record address range."""


def check():
    lo = 0x100070
    assert ((0x101040+28) & ~7) >= lo
    entries = range(0x104000, 0x800000-31, 8)
    for p in entries:
        link = p+28
        assert lo <= p < p+8 < link & ~7
        assert link == (link & 0xffffffff)
    print(len(entries), "entry addresses")


if __name__ == "__main__":
    check()
