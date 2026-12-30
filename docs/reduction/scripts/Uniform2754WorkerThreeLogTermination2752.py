"""Arithmetic for the bounded log signer's local termination obligations.

The instruction, layout and probability inputs are hypotheses of the note.
This checks their composition. No image, random samples or Lean build needed.
"""
from fractions import Fraction as Q

D = 1 << 21
N = 16 * D
K = 15
BLOCKS = (650000, 1, 9000000, 0)
ORDINARY = (4415500000, 470, 2830000000, 1000000)


def whole(prices):
    entry, scan, attempt, finish = prices
    delta = attempt - D * scan
    assert delta >= 0

    def left(i, j):
        if j >= K or i + D * j >= N:
            return finish
        return scan * (N - i - D * j) + attempt + (K - 1 - j) * delta + finish

    for j in range(K):
        # On each interval the inequalities are affine in the scan slack.
        # A skip stops at one and a retry stops through D+1 or on slot 15.
        limit = N - D * j
        for slack in (1, 2, D + 1, D + 2, limit):
            i = limit - slack
            assert 0 <= i < limit
            rest = left(i, j) - scan
            skip = left(i + 1, j)
            retry = attempt + left(i + 1, j + 1)
            assert skip <= rest and retry <= rest
            if slack > 1:
                assert skip == rest
            if j + 1 < K and slack > D + 1:
                assert retry == rest

    total = entry + left(0, 0)
    assert total == entry + scan * (2**22) + attempt * K + finish
    # Second derivation by the actual number k of payments.
    assert total == max(entry + scan * (N - D * max(0, k - 1)) + attempt * k + finish
                        for k in range(K + 1))
    return total


def layout():
    # Root, two (start, limit) pairs, capacity and root modulus at launch.
    data = (
        (0x92040, 0xC0000, 0x115D80, 0x181260, 0x1D6FE0, 10988, 90),
        (0x92040, 0xC0000, 0x1086C0, 0x162F30, 0x1AB5F0, 9270, 78),
        (0x92040, 0xC0000, 0x11C300, 0x18F6C0, 0x1EB9C0, 11800, 124),
        (0x101040, 0x104000, 0x163B40, 0x1DB550, 0x23B090, 12250, 128),
    )
    for f, a, l, b, r, c, m in data:
        assert (f + 64) ^ 64 == f + 128
        assert f + 3 * 64 <= a < l and l + 32 * c <= b < r and r + 32 * c < 2**24
        assert 0 < m <= 128 and 512 <= 32 * c
        for start, limit in ((a, l), (b, r)):
            assert start % 8 == 0 and start + 32 * c == limit
            assert limit + 4 * (m - 1) + 4 <= limit + 512
            assert start + 32 * (c - 1) + 28 + 4 == limit


def account():
    c, p = 59570, 59749949
    b = 2 * c + 35 * 13 + 412 * 22 * 54 + 1
    o = 58 * p + 404 * (24 * c + 6) + 35 * 100000 + 412 * (1000 + 22 * 80 * 320) + 10**7
    assert b <= BLOCKS[0] and o <= ORDINARY[0]
    assert 1 <= BLOCKS[1] and 101 + 2 + 322 <= ORDINARY[1]
    assert 3 <= ORDINARY[3]
    print("entry", b, o)

    # HT2, HT1, HT0. The pass through the owner has separate maxima below.
    builders = [(570411, 124854769), (917683, 211107625), (570411, 124854726)]
    fixed = [(b, cycles - 130 * b) for b, cycles in builders]
    for h, calls in enumerate((780143, 793974, 807293), 4):
        sites = sum(min(2049, 2**(j + h + 1)) for j in range(2, 46))
        assert sites <= 87593 and calls <= 807293
        assert 161 * sites + 38 * (calls - sites) + 200000 <= 150000000 - 130 * 807293
    tips = max(16 * 616, 32 * 274, 64 * 211)
    fixed.append((807293 + tips * 49, 150000000 - 130 * 807293 + tips * (9000 - 130 * 49)))

    # c, C, P, M. Maximize the owner columns independently.
    owners = [(12250, 54916, 173287348), (12250, 56420, 171662868), (12250, 63620, 171981188)]
    rows = [(10988, 101064, 144058636, 1328199), (9270, 101520, 108655362, 1090041),
            (11800, 98224, 162441248, 1100000), (*map(max, zip(*owners)), 1150000)]
    assert 14 * 65536 + 6058 + 10**6 + 80441 < 4000000
    blocks = ordinary = 0
    for name, (c, cap, pairs, offers), (b, o) in zip(
            ("HT2", "HT1", "HT0", "Owner"), rows, fixed, strict=True):
        assert min(b, o, pairs - c**2) >= 0
        b += 2 * cap + offers
        o += 11 * (pairs - c**2) + 2560 * 2 * c + 764 * cap + 206 * offers + 4000000
        blocks += b
        ordinary += o
        print(name, b, o)
    assert blocks <= BLOCKS[2] and ordinary <= ORDINARY[2]
    assert 130 * blocks + ordinary == 3934094542
    print("paid", blocks, ordinary)
    assert [130 * b + o for b, o in zip(BLOCKS, ORDINARY)] == [4500000000, 600, 4000000000, 1000000]
    blocks, ordinary = whole(BLOCKS), whole(ORDINARY)
    cycles = 130 * blocks + ordinary
    assert cycles == 67017582400 < 2**36
    print("whole", blocks, ordinary, cycles, "spare", 2**36 - cycles)


def exhaustion():
    # The four inputs are conditional stage bounds, including bucket exits.
    rates = (1464148188, 2762775577, 3208758270, 39202061)
    alpha = Q(2**81 * 39 * 135 * 255**15 * 16773 * 5713, 2**256)
    last = Q(512 * 512 * 813696 * 197 * 64 * 2**46 * 255**15 * 16773, 2**256)
    u, v = 1 - Q(123456, 10**10), Q(98704, 10**18)
    assert 1 - u <= alpha - (K - 1) * last and alpha * sum(rates) / 10**18 <= v

    scale = 10**10
    r, t = Q(120001, 120000), 125000000
    lo = int(scale * r)
    hi = lo + 1
    assert lo <= scale * r <= hi
    for _ in range(21):
        lo, hi = lo * lo // scale, -(-hi * hi // scale)
    assert 38880000 * scale <= lo <= hi <= 39000000 * scale
    assert r * (u + v * 39000000) < 1 and u + v * t < 1
    ratio = (Q(1, 38880000**16) + Q(1, t**K)) * 2**395
    assert ratio < Q(58, 10000)
    print("scaled power", lo, hi)
    print("stop bound / target, upper trillionths", -(-ratio.numerator * 10**12 // ratio.denominator))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    layout()
    account()
    exhaustion()
