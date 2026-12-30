"""Check lower returns, per-layer allowance and the four-row sum."""


def check():
    for d2 in range(992):
        depth = (8, 9 if d2 < 960 else 8, 8)
        costs = [699*d + 688 + r + a for d, r, a in zip(depth, (566, 405, 424), (4, 4, 1))]
        assert costs in ([6850, 7388, 6705], [6850, 6689, 6705])
        for c in costs:
            assert 54 <= c <= 7388 <= 3082492
    assert 6850 + 3075642 == 7388 + 3075104 == 3082492
    blocks = 2100738 + 2210764 + 1866859 + 2746229
    ordinary = 718329201 + 695328043 + 671974160 + 688266438
    assert blocks == 8924590 and ordinary == 2773897842
    print('992 middle rows, maximum 7388, totals', blocks, ordinary)


if __name__ == '__main__':
    check()
