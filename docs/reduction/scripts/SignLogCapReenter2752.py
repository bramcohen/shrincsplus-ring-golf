"""Check both reveal calls and their pre-call program counters."""


def check():
    for entry, word, dest, success, miss in (
        (0x1E00, 0x3E0020EF, 0x41EC, 0x1F0C, 0x143C),
        (0x1F64, 0x7D8010EF, 0x3748, 0x2054, 0x8CD8),
    ):
        assert word & 0xFFF == 0xEF and word < 2**31
        offset = ((word >> 20 & 1) << 11) | (word & 0xFF000) | ((word >> 21 & 1023) << 1)
        assert entry + 12 + offset == dest
        assert {success, miss, 0x136C}.isdisjoint(range(entry, entry + 16, 4))
        print(hex(entry), hex(dest))


if __name__ == "__main__":
    check()
