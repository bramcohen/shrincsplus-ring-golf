"""Check the remaining work at frame five with the installed slot prices."""


def tri(n):
    return n * (n - 1) // 2


def drain(turns):
    return 26 + 6041 * turns + 2097152


def check():
    caps = (7183, 7183, 1492, 1492)
    total = sum(caps)
    squares = sum(c * c for c in caps)
    rectangles = 7183**2 + 1492**2  # count just the root and frame two
    twins = 8 * sum(tri(2 * c) - tri(c) for c in caps)
    reserve = twins + 8 * squares + 9 * rectangles + 1500 * (2 * total)
    fixed = (2 * 49220909 + 1101857280 + 1514664305 +
             2 * drain(10167) + drain(4476) + 17 * total)
    assert total == 17350 and squares == 107643106 and rectangles == 53821553
    assert fixed == 2871427097 and reserve == 2689236697
    for cap in sorted(set(caps)):
        fill = 0
        for n in range(cap, -1, -1):
            if n < cap:
                fill += 7 * n + 51
            assert fill + 17 * (cap - n) <= 8 * (tri(cap) - tri(n)) + 1500 * (cap - n)
    extra = 190000000
    assert fixed <= reserve + extra
    ordinary = 90000000 + 4107830338 + extra
    blocks = 380724 + 119140
    assert ordinary <= 4408522852 and blocks <= 609051
    assert 4408522852 - extra == 4218522852
    assert 4288985052 - extra == 4098985052
    assert ordinary - 4288985052 == 98845286
    assert 4408522852 - ordinary == 20692514
    print('constant slack', reserve + extra - fixed)
    print('ordinary slack', 4408522852 - ordinary, 'block slack', 609051 - blocks)


if __name__ == '__main__':
    check()
