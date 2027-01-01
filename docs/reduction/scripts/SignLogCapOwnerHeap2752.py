"""Check the owner traversal and callback split."""


def check():
    worst = 700_000_000 + 12_265 * 1_150_000 + 84_845
    assert worst == 14_804_834_845 < 2**36
    print(worst, 2**36 - worst)


if __name__ == "__main__":
    check()
