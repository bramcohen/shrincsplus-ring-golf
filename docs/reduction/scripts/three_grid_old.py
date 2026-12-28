"""Old B and C charges at the aligned row-10 pilot, width 16."""
from fractions import Fraction as Q

M = 2049


def step(z, bit):
    return (2*z + bit) % M


def quiet(z, bit, date):
    # All-zero target. True contact flags only, including outer up to date 26.
    child = step(z, bit)
    return (child != 1 and step(z, 1-bit) != 1 and
            (date == 27 or 2*child % M != 3) and (date != 27 or child != 0))


def follow(z, code, start, end):
    for date in range(start, end):
        bit = (code >> (end-date-1)) & 1
        assert quiet(z, bit, date)
        z = step(z, bit)
    return z


def count():
    # Count the completely quiet cut fiber, for each terminal site.
    counts = [int(1 <= i <= 15) for i in range(M)]
    for date in range(28):
        nxt = [0] * M
        for z, n in enumerate(counts):
            for bit in (0, 1):
                if quiet(z, bit, date):
                    nxt[step(z, bit)] += n
        counts = nxt
    return counts


def ceil_sites(n):
    return (n+M-1)//M


def bounds():
    total = 15 << 28
    peak = ceil_sites(16 << 28) - (1 << 28)//M
    idle = 1
    for v in range(7, 28):
        sites = max(0, (16 << v)//M - ceil_sites(1 << v))
        if v <= 15:
            peak -= sites * ((1 << (28-v))//M + 3*((1 << (27-v))//M))
        earlier = sum(2 * ceil_sites(16 << i) * ceil_sites(1 << (v-i)) for i in range(7, v-9))
        idle -= Q(3 * max(0, sites-earlier), 30 << v)
    return peak, idle


if __name__ == '__main__':
    code = 50201
    assert follow(code >> 15, code, 0, 15) == 1025
    assert step(1025, 0) == 1 and step(1025, 1) == 2
    counts = count()
    for t, site, suffixes in [(32, 1985, [1989, 4038]), (36, 2045, [0, 2049])]:
        for x in suffixes:
            assert follow(2, x, 16, 28) == site
        z = site
        for date in range(28, t):
            assert z not in (0, 1024, 1025)
            z = step(z, 0)
        assert z == 1025 and step(z, 0) == 1
        print(t, counts[site], float(Q(counts[site], 15 << 17)))
    cap, idle = bounds()
    assert max(counts) == counts[2045] <= cap
    print('peak cap', cap, float(Q(cap, 15 << 17)))
    print('idle cap', idle, float(idle))
