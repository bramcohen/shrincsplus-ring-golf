"""Check the actual stopping rule modulo 2049 before comparing its fees.

Run with python3 -B tools/incomplete_history_check.py. Translation normalizes
the target parent to zero. Both final orientations are tested.
"""
from itertools import product


def children(p):
    return (2*p % 2049, (2*p+1) % 2049)


def signed(x):
    return (x+1024) % 2049 - 1024


def stops():
    normal = set()
    pairs = set()
    for target, parent, bit in product(range(2), range(2049), range(2)):
        point, partner = children(parent)[::1 if bit == 0 else -1]
        if point in (target, 1-target) or partner == 1-target:
            d = signed(point-target)
            assert abs(d) <= 2
            if point != 1-target:
                assert d * (2*target-1) != 1
            normal.add(d)
        # Previous failure with no visit: only the other parent can be used.
        if parent == 1-target:
            continue
        for child, end in product(range(2), repeat=2):
            if children(1-target)[child] not in children(parent):
                continue
            d = signed(point-children(target)[end])
            assert abs(d) <= 4
            if d*(2*end-1) == 1:
                assert child != end
            pairs.add(d)
    assert normal == set(range(-2, 3))
    assert normal | pairs == set(range(-4, 5))
    return sorted(normal | pairs)


def windows(offsets):
    tests = hits = 0
    excess = set()
    for t in range(2, 29):
        c = (t-1) % 4
        for release in range(max(1, t-10), t+1):
            age = t-release
            ordinary = 2 if release > t-1-c-(8 if c >= 2 else 12) else 1
            for j in range(11-age):
                length = 2**(age+j)
                for d in offsets:
                    tests += 1
                    # Intersect each released interval with the union over
                    # the odd suffixes of the reflected target.
                    tails = range(1, 2**age, 2) if age else [0]
                    if not any((1024+(h-1)*2**j-d*length) % 2049 < length or
                               (d*length-1024-(h-1)*2**j) % 2049 <= 2**j
                               for h in tails):
                        continue
                    hits += 1
                    fee = ordinary * (1 if abs(d) <= 1 else 2 if abs(d) == 2 else 4)
                    if length*fee < 2048:
                        assert length*fee*2 >= 2048
                        excess.add((t,release,d,j))
    assert excess == {(t,t,1,9) for t in range(2,29)}
    print('windows, intersections, single-owner exceptions:', tests, hits, len(excess))


if __name__ == '__main__':
    windows(stops())
