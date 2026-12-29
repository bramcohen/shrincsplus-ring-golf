"""Check the first-return exception set and the extent of each tip."""


def check():
    exceptional = []
    for j in range(1, 824):
        for d in (0, 4, 8, 12, 16, 20, 24, 28, 40):
            q = 0x92000+64*j+(d & ~7)
            assert 0x92040 <= q < 0x9ee00
            if q in (0x9a000, 0x96018):
                exceptional.append((j, d))
        if j >= 412:
            k = j-100 if j < 512 else j-512
            assert 0 <= k < 412
            assert 0x80000+72*(k+1) <= 0x92000
    assert exceptional == [(256, 24), (256, 28), (512, 0), (512, 4)]
    print("7407 fields", exceptional)


if __name__ == "__main__":
    check()
