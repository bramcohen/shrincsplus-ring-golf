"""Check the arithmetic in LogCapLocal2752. No simulation or path claims."""
if not __debug__:
    raise RuntimeError("Enable assertions")


def entry():
    c, d = 59570, 29785
    q, r = 119499898, 59749949
    assert (2*d, 2*r) == (c, q)
    walk = 24*q + 14*r + 1500*(3*c + 3*d + 824)
    assert 380724 + 2*c == 499864 <= 609051
    assert 90000000 + walk == 4197830338 < 4288985052
    assert 609051 + 1 <= 650000
    assert 4288985052 + 4 + 55530 == 4289040586
    assert 4408522852 + 4 + 55530 == 4408578386 == 4415500000 - 6921614
    print("entry arithmetic passes")


def search(c, p, total, offers):
    return (2*total + offers,
            11*(p-c*c) + 5120*c + 764*total + 206*offers)


def rows():
    # Layer order HT2, HT1, HT0.
    specs = [(10988, 144058636, 101064, 1328199),
             (9270, 108655362, 101520, 1090041),
             (11800, 162441248, 98224, 1100000)]
    builders = [(570411, 124854769), (917683, 211107625), (570411, 124854726)]
    expected = [(2100738, 718329201), (2210764, 695328043), (1866859, 671974160)]
    for i, (spec, (b, cycles), (blocks, ordinary)) in enumerate(
            zip(specs, builders, expected, strict=True)):
        u, v = search(*spec)
        assert (b+u, 4+cycles-130*b+v+14*65536+3082492) == (blocks, ordinary)
        assert (3075642 if i == 0 else 0) + (6850, 7388, 6705)[i] <= 3082492
        assert u + v - 206*spec[-1] + (12244+56)*spec[-1] + 1000000 < 2**36
    assert 6058 <= 3075642
    assert 56+39+73+25 == 193 <= 206
    for f in range(14):
        old = 206 + (14-f)*65536
        assert 56+39+12179+61 <= old
        assert 56+39+12179+61 + (13-f)*65536 <= old
        assert 56+39+73+25 + (14-f)*65536 <= old
    tips = max(16*616, 32*274, 64*211)
    b, o = search(12250, 173287348, 63620, 1150000)
    assert 4000000 - 14*65536 - max(84945, 54) == 2997551
    owner = (807293+tips*49+b, 45051910+tips*2630+o+4000000)
    assert owner == (2746229, 688266438)
    assert sum(x for x, _ in expected) + owner[0] == 8924590 <= 9000000
    assert sum(x for _, x in expected) + owner[1] == 2773897842 <= 2830000000
    print("callback split and row arithmetic pass")


def ledger(start, scan, pay, finish):
    n, d = 2**25, 2**21
    assert pay >= d*scan
    # At exactly k payments, the last payment starts before n-d*(k-1).
    # Include k=0. For k>0 a trailing skip cannot exceed the earlier limit.
    cap = max(start + (n-d*max(k-1, 0))*scan + k*pay + finish for k in range(16))
    assert cap == start + 2**22*scan + 15*pay + finish
    for j in range(15):
        last = n-d*j
        assert 0 < last <= n < 2**64 and j+1 < 26
        assert 26-(j+1) > 0 and (j+1)*d < 2**64
        # The differences are affine in the scan index on each interval.
        for i in (0, last-d-1, last-d, last-2, last-1):
            assert 0 <= i < last
            def rest(x, y):
                if y >= 15 or x+d*y >= n:
                    return finish
                return (n-x-d*y)*scan + pay + (14-y)*(pay-d*scan) + finish
            assert rest(i, j) >= scan + max(rest(i+1, j), pay+rest(i+1, j+1))
    return cap


entry()
rows()
blocks = ledger(650000, 1, 9000000, 0)
ordinary = ledger(4415500000, 470, 2830000000, 1000000)
assert (blocks, ordinary) == (139844304, 48837822880)
assert 130*blocks + ordinary == 67017582400 == 2**36-1701894336
print("guard and ledger arithmetic pass")
