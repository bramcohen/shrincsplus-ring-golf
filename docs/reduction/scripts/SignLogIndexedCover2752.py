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
    assert 310 + 5523 == 5833 and 424 + 5634 == 6058
    assert 5833 + 2794000000 + 5 <= pay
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
    layers = [(2100738, 718329201), (2210764, 695328043), (1866859, 671974160)]
    for pad in range(14):
        for draw in (0, 1):
            assert 65536 * draw + 65536 * (14-pad-draw) == 65536 * (14-pad)
            assert 40 + 106 + 61 + draw * 65536 == 207 + draw * 65536
    limits = [721000000, 698000000, 674000000]
    for (blocks, ordinary), limit in zip(layers, limits):
        assert blocks + ordinary - 3082492 + 684*9 + 682 <= limit
    assert sum(limits) + 700000000 + 567 + 346 + 359 + 45 <= 2794000000
    assert 44000000 + 2794000000 + 5 <= pay
    lower = sum(blocks + ordinary for blocks, ordinary in layers)
    owner = 2746229 + 688266438
    assert lower + owner + 50 < pay
    print(f"three lower rows and owner, {pay-lower-owner-50} spare steps")
    total = 4_416_150_000 + reserve(0, 0)
    assert total == 62_805_287_472 < 67_017_582_400
    print(f"{payments} capped rows, {total} interpreter steps")


if __name__ == "__main__":
    check()
