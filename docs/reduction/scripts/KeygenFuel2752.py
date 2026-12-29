"""Integer check of the conditional bounds in KeygenFuel2752.md."""

from collections import Counter


def cap(j):
    # Uniform2752TopScan.row and cap, only below the root.
    assert 2 <= j < 824
    for end, target in ((4, 7183), (8, 1492), (16, 543), (32, 263),
                        (64, 180), (128, 144), (206, 140), (256, 14),
                        (412, 13), (824, 5)):
        if j < end:
            return target
    raise AssertionError(j)


def bounds():
    first, retry = Counter(), Counter()
    first["tips"] = 412 * 111 * (5 + 1)
    retry["tips"] = 412 * (111 * 5 + 4 + 86)
    for j in range(1, 412):
        left, right = cap(2 * j), cap(2 * j + 1)
        x = left + right
        u = 40 + 4 * x
        if j == 1:
            first["root"] = (x + 2) * u + 6
            retry["root"] = (8 * right + 6) * left + 6
            continue
        c = cap(j)
        first["joins"] += (x + c + 2) * u + c * (51 + 7 * c)
        retry["more"] += (2 * (c + x) + 3) * (100 + 8 * x + 7 * c)
        retry["grid"] += 11 + (8 * right + 6) * left
        retry["hits"] += c * (7 * c + 16 + 14 * c + 58)
        retry["filter"] += 8 * c + 10
    return first, retry


def main():
    first, retry = bounds()
    bp = sum(map(cap, range(2, 824)))
    br = 2 * bp - 412 * 5
    assert (bp, br) == (59570, 117080)
    ml, bl, xl = 29215287 + 9 + 60915, 380723, 87035316 + 9 + 60915
    mp, mr = sum(first.values()), sum(retry.values())
    blocks = bl + bp + br
    aux = xl + 4 * (mp + mr)
    limit = 130 * blocks + aux
    total = limit + 12 + 104 + 1 + 130 * 3
    assert ml + mp + mr <= limit and total < 2**36
    print("first", dict(first), mp)
    print("retry", dict(retry), mr)
    print("steps", ml + mp + mr, "blocks", blocks, "aux", aux)
    print("tree", limit, "cycles", total, "spare", 2**36 - total)


if __name__ == "__main__":
    main()
