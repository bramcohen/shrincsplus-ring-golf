"""Arithmetic for the owner walk. No evaluation of a candidate or its hash."""
CAPS = ((12250, 2640, 1250, 616),
        (12250, 2640, 1250, 162, 274),
        (12250, 2640, 1250, 162, 77, 211))
OFFER = 1150000
LIMIT = 14
BUDGET = (1938936, 655300207)


def prices(caps):
    height = len(caps)
    slots = sum((1 << d) * c for d, c in enumerate(caps, 1))
    tips = (1 << height) * caps[-1]
    tests = sum((1 << d) * c*c for d, c in enumerate(caps[1:], 1))
    twins = sum((1 << d) * c*(c-1) for d, c in enumerate(caps[1:], 1))
    indexed = 2 * caps[0]
    # Cover the partially completed path, including a final full request.
    requests = slots + height
    scans = requests + slots
    control = (100 * requests + 100 * scans + 200 * slots
               + (11 + 56) * indexed + 256)
    assert control <= 764 * slots
    # Tips issue inside the menu. Only internal slots issue the pair hash.
    blocks = (slots - tips) + 49 * tips + OFFER
    ordinary = (4 * tests + 7 * twins + 2560 * indexed + 764 * slots
                + 2630 * tips + 206 * OFFER + 65536 * LIMIT)
    assert blocks <= BUDGET[0] and ordinary <= BUDGET[1]
    return height, slots, tips, tests, twins, blocks, ordinary


def check():
    # Each cache hit omits a chain and a launch, never adds one.
    side = 12 + 9 + 2 * (9 + 2 + 15) + 11 + 4
    outside = 7 + 22 + 2 * side + 50
    assert outside == 255
    assert 4 * outside + 6 * 259 <= 2630
    assert 6 * 8 + 1 == 49
    assert 56 + 39 + 73 + 25 <= 206
    assert 56 + 39 + 12200 + 25 <= 206 + 65536
    assert 807293 + BUDGET[0] == 2746229
    assert 32853187 + 24580 + 3519 + BUDGET[1] + 84945 == 688266438
    rows = [prices(caps) for caps in CAPS]
    for row in rows:
        print(*row)
    margin = BUDGET[0] - max(row[-2] for row in rows)
    assert margin == 77124
    assert 63620 + 48 * 13504 + OFFER == BUDGET[0] - margin
    print("block margin", margin)
    coarse = (11 * 23224848 + 2560 * 24500 + 764 * 63620
              + 2630 * 13504 + 206 * OFFER + 65536 * LIMIT)
    assert BUDGET[1] - coarse == 15168175
    print("ordinary margin", BUDGET[1] - coarse)


if __name__ == "__main__":
    check()
