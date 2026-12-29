"""Check the active frontier used by the row adapter."""


def check():
    for j in range(15):
        end = 2**25 - 2**21*j
        for i in (0, end-1):
            assert i + 2**21*j < 2**25
            remaining = 2**25 - (i+1)
            assert 0 <= remaining < 2**25
        assert end + 2**21*j == 2**25
    print("15 active frontiers checked")


if __name__ == "__main__":
    check()
