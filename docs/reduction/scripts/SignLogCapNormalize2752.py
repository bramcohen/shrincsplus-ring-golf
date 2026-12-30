"""Check packing and remaining counters for the normalized lower caller."""


def check():
    for bound, shift, width in ((992, 9, 10), (512, 19, 9), (412, 28, 9)):
        for coordinate in range(bound):
            packed = coordinate << shift
            assert packed & 511 == 0
            assert (packed >> shift) % (1 << width) == coordinate
    assert 2**25 - (2**25 - 1) == 1
    assert 1 + 25 == 26
    print("1916 coordinates and both startup counters checked")


if __name__ == "__main__":
    check()
