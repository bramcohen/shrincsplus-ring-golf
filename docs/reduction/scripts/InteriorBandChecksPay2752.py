"""Finite checks for InteriorJointClosure2752 §3.4. No repository imports."""
from fractions import Fraction as Q
from itertools import product
from math import factorial


def states():
    size = good = 0
    for b, d, f, c, mark in product(range(12), range(13), range(8), range(29), (0, 1)):
        size += 1
        active = b == 11 and d == 0 and f in (0, 4) and c <= 12
        addr = (d, f, c) if active else (0, 0, 0)
        assert addr[0] == 0 and addr[1] in (0, 4) and addr[2] <= 12
        good += active
    assert (size, good) == (72384, 52)
    for f in range(8):
        assert (2 * ((2 * f) % 8)) % 8 in (0, 4)
    for j, d in product(range(28), range(13)):
        first = j // 4
        dest = (j + 1 + (d - 1) % 6) // 4 if d else first
        path = [d if first < b <= dest else 0 for b in range(12)]
        assert path[0] == path[11] == 0
        if dest > first:
            assert path[first:first+2] == [0, d]
            assert path[dest:dest+2] == [d, 0]
    print("states", size, "active terminal", good, "change paths", 28 * 13)


def channels():
    local = 0
    for j, length in product(range(1, 28), (2, 6)):
        first = j // 4
        pending = set()
        for b in reversed(range(11)):
            here = {i+t for i in range(1, length+1) for t in (0, 6)
                    if (j+i)//4 == b}
            assert pending.isdisjoint(here) and 0 not in (pending | here)
            if b == first:
                local += len(here)
                assert len(pending | here) == 2*length
                pending.clear()
            else:
                pending.update(here)
        assert not pending
    assert local == 144
    for z in range(6):
        # Immediate, compulsory and all releases, in units of 1/128.
        assert 2*(1 << (5-z)) + sum(1 << (6-i) for i in range(z+1)) == 128
    for hi, c, h, m, r in product(range(1, 29), range(13), range(13), range(15), (0, 1)):
        if not (0 <= c+m+r-h <= hi) or m+r > 14:
            continue
        for lo in (0, hi):
            core = lo == 0 or h+lo < c+m+r
            tail = lo == 0 or lo < c+m+r-h
            assert core == tail == (lo == 0)
    for required in (0, 1, 2, 4, 8):
        for free in (0, 1, 2, 4, 8):
            if free & required:
                continue
            left = right = rejected = total = 0
            for mask in range(16):
                mass = mask+1
                cost = 2**(mask & ~free).bit_count()
                total += mass
                if mask & required != required:
                    rejected += mass
                elif mask == required:
                    left += mass * cost
                else:
                    right += mass * cost
            assert left == (required+1)*2**required.bit_count()
            assert left + right <= 16*(total-rejected)
    assert [i for i in range(0, 16*256, 2049) if i//256 != 2] == [0, 2049]
    for d in range(1, 46):
        mult = (2**d + 2048)//2049
        extra = max(0, Q(2048, 2**d)-1)
        assert Q(mult, 2**d) <= (1+extra)/2048
    for i in range(4):
        z = 2 << i
        assert 16-z+z == 16
    print("same-block keys", local, "mixtures", 6, "lags", 45)


def sweep():
    # Each triple is (date, tie order, optional ordinary slot).
    # Enumerate a superset of role dates. Repetitions within one role
    # preserve their internal order by stability.
    checked = 0
    for j in range(28):
        rows = [(s, typ, None) for s in range(44) for typ in (0, 1)]
        rows += [(s, 2, None) for s in range(j + 1, j + 10)]
        rows += [(s, 3, t) for t in range(44) if t != j
                 for s in range(t, min(45, t + (1 if t < j else 9)) + 1)]
        rows.sort()
        def key(x):
            s, _, t = x
            return s // 4, t is not None and j < t and t // 4 == s // 4
        order = sorted(rows, key=key)
        pos = {x: i for i, x in enumerate(order)}
        assert len(pos) == len(rows)
        for i, x in enumerate(rows):
            s, _, t = x
            for y in rows[i+1:]:
                if pos[x] > pos[y]:
                    assert key(x)[1] and not key(y)[1]
                    assert s // 4 == y[0] // 4 and 0 <= y[0] - s <= 3
            if t is None:
                continue
            a = 4 * (t // 4)
            stop = a if t < j else a + 4
            assert all(pos[(r, typ, None)] < pos[x]
                       for r in range(stop) for typ in (0, 1))
            if t < j:
                assert a <= s <= a + 4
            elif s >= stop:
                assert stop <= s <= stop + 10
            else:
                for r in range(a, a + 4):
                    assert (r+1 <= s <= r+11) or (s <= r <= s+3)
            checked += 1
    print("ordinary date checks", checked)


def rates():
    live = 0
    for k, s in product(range(3), range(46)):
        u, n = 16 << k, 1 << s
        assert (u*n <= 1024) == (s <= 6-k)
        if u*n <= 1024:
            continue
        hits = (u*n + 2048)//2049 - n//2049
        per = Q(2048 * hits, (u-1)*n)
        for q in range(4, 29):
            num, den = q*2048*hits, (u-1)*n
            L = Q(q) if q*den >= num else Q(num, den)
            assert L >= q and L/q >= per and (s != 45 or L == q)
            live += 1
    for m in range(29):
        assert Q(1, 2048**m) * Q(1, 2**m * factorial(m)) == Q(1, 4096**m * factorial(m))
    print("live rates", live, "arrival divisors", 29)


def ticks():
    base = 2224520771
    limit = 4271 * (1 << 19)
    for scale in (Q(1), Q(257, 256)):
        for j in range(28):
            factor = Q(1)
            for b in range(11):
                if b == j//4:
                    factor /= scale
            assert scale * factor == 1
        cap = -(-(scale * base) // 1)
        assert limit == 2239234048
        assert limit - cap == (14713277 if scale == 1 else 6023742)
        print("scale", scale, "ticks", cap, "spare", limit-cap)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    states()
    channels()
    sweep()
    rates()
    ticks()
