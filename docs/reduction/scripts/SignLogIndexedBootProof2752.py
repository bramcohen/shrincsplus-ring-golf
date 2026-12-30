"""Check capped boot costs and separation of the six token/quotient words."""


def check():
    copy = 14382
    split = 1324
    counts = 16517 + 19637
    narrow = 7 + 9 * 398
    seed = 19 + 1 + 10
    assert copy + split + counts == 51860
    assert narrow + seed == 3619
    suffix = 4 + 1 + copy + split + counts + narrow + seed + 33
    assert 4416094483 + suffix == 4416150000
    words = range(4992, 5040, 8)
    writes = [(0x10000, 0x40000), (160256, 163440), (4096, 4192),
              (0x18D0, 0x18F0)]
    for start, end in writes:
        assert end <= 0x70010
        for word in words:
            assert word + 8 <= start or end <= word
    print(f"{len(words)} words retained, {suffix} steps outside the top call")


if __name__ == "__main__":
    check()
