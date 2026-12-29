"""Check the interpreter budget and both boundaries of every capped row."""


def check():
    scans, slope, payments = 2**25, 2**21, 15
    scan, pay = 471, 2_839_000_000

    def reserve(i, j):
        return scan * (scans - i) + pay * (payments - j)

    def active(i, j):
        return j < payments and i + slope*j < scans

    assert 12 + 1 + 61 + 1 + 314 + 7 <= scan
    assert 13 + 4 + 33 <= 50
    for j in range(payments):
        bound = scans - slope*j
        for i in (j, bound - slope - 2, bound - slope - 1, bound - 1):
            if not j <= i < bound:
                continue
            assert active(i, j)
            assert active(i+1, j) == (i+1 < bound)
            assert active(i+1, j+1) == (j+1 < payments and i+1 < bound-slope)
            assert reserve(i, j) == scan + reserve(i+1, j)
            assert reserve(i, j) == scan + pay + reserve(i+1, j+1)
    total = 4_416_150_000 + reserve(0, 0)
    assert total == 62_805_287_472 < 67_017_582_400
    print(f"{payments} capped rows, {total} interpreter steps")


if __name__ == "__main__":
    check()
