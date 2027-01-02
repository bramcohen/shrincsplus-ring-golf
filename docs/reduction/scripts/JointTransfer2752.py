"""Check flag dependence and source windows before substituting numerical donors."""
from collections import Counter


def previous(flags, block, donor):
    lag = block - donor//4
    return not 1 <= lag <= 3 or bool(flags & (1 << (lag-1)))


def sites(j):
    for t in range(44):
        yield "extra",t,t,t//4,36
        if t != j:
            for s in range(t,min(46,t+(2 if t<j else 10))):
                yield "slot",t,s,t//4,min(t,36)
    for s in range(j+1,j+10):
        yield "first",j,s,j//4,36
    yield "guard",44,44,11,36


flags = Counter()
for bits in range(512):
    f = 0
    for b in range(12):
        assert f < 1<<min(3,b)
        if b == 10:
            assert f % 2 == 0
        if b == 11:
            assert f in (0,4)
        for d in range(max(b-3,0),b):
            assert previous(f,b,4*d) == bool(bits & (1<<d))
            flags["rolling"] += 1
        f = (2*f + ((bits>>b)&1))%8
for j in range(1,28):
    for b in range(9):
        required = 1 << (j%4) if j//4==b else 0
        for mask in range(16):
            if mask & required != required:
                continue
            for i in range(4):
                if mask & (1<<i) and 4*b+i != j:
                    assert mask != required
                    flags["active"] += 1
        for mask in range(16):
            if mask != required:
                continue
            for i in range(4):
                if j < 4*b+i <= j+6:
                    assert mask & ~(1 << i) == mask
                    flags["quiet"] += 1
print("flags",dict(flags))

stats = Counter()
for j in range(1,28):
    for kind,t,s,b,limit in sites(j):
        for donor in range(36):
            if donor == j or not (9 if kind=="guard" else 10) <= s-donor <= 19:
                continue
            assert donor < limit and donor < t
            for f in range(8):
                packed = f | {"guard":3,"extra":1}.get(kind,0)
                assert previous(f,b,donor) == previous(packed,b,donor)
            stats[kind] += 1
            stats["same block"] += b == donor//4
        for turn in range(44):
            if s-turn == 11 or (kind=="guard" and s-turn==10):
                assert turn//4 == (s-11)//4 < 9
                assert (turn<4) == (11<=s<=14)
                stats["run exit"] += 1
        for z in range(6):
            d = s-(j+z+2)
            if kind=="guard":
                assert d>=10
            if d == 10:
                assert 12 <= s-j <= (13 if z<=1 else 17)
                stats["separate exit"] += 1
print("timings",dict(stats))
