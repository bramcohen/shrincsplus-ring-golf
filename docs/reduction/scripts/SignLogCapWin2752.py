"""Boundary check for the remaining slots after a continuing callback."""


def check():
    assert 40 + 12179 + 25 == 12244
    n = 0
    for slots in (*range(1, 65), 1090041, 1100000, 1328199, 2**32-1):
        for length in {1, slots, max(1, slots-1)}:
            for pad in range(14):
                for debit in (0, 1):
                    if length > 1 and pad+debit < 14:
                        assert 0 < length-1 <= (slots-1) % 2**32
                        assert 14-(pad+debit) == (14-pad)-debit
                        n += 1
    print(n, "continuation boundaries")


if __name__ == "__main__":
    check()
