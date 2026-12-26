"""Check the refined pre-j rates and three sharp examples with legal tickets."""

import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeHistory import lower, pin, upper
from Uniform2754WorkerThreeLeft import route
from Uniform2754WorkerThreePending import N, children, step, words_for


def advance(sites, turns=(0, 1)):
    return {b: {(step(x, v) - b) % N for x in sites for v in range(2)} for b in turns}


def delay():
    """Propagation from all restart types before their first possible distant observation."""
    origins = [
        (10, 0, {1, -1}),
        (9, 0, {2, -2}),
        (9, 0, {1023, -1023}),
        # Both resolving turns of the sibling parent, with target turn fixed.
        (10, 1, advance({1025}, [0])[0] | advance({1024}, [1])[1]),
    ]
    for b in (4, 5, 6):
        origins.append((11, b, set(range(1 - (1 << b), 1 << b)) - {0}))
    total = 0
    for earliest, start, sites in origins:
        for i in range(start + 1, earliest):
            nxt = advance(sites)
            for bit, states in nxt.items():
                cold = 1023 if bit else 1026
                forbidden = {0, 1024, 1025, cold, (1 - 2 * bit) % N}
                assert states.isdisjoint(forbidden), (earliest, start, i, bit)
                total += len(states)
            sites = nxt[0] | nxt[1]
    assert total == 45752
    return total


def lag_ten():
    """Check that the other center parent cannot meet the pin at lag ten."""
    total = 0
    for i in range(9):
        for bits in range(1 << (10 - i)):
            turn = bits >> (9 - i)
            for x in range(1 + (1 << i)):
                site = pin(i, x, bits)
                other = 1024 + turn
                assert (site - 1024 * other) % N >= 1024
                total += 1
    assert total == 11260
    return total


def rates(b, e, h, lag, negative):
    if h + 1 < e:
        return Fraction(0), Fraction(0)

    def suffix(i):
        return upper(i) if lag else 1 << i

    n = lower(h + lag) if lag else 1 << h
    if b:
        n -= suffix(h + lag - b)
    n -= sum(3 * upper(i) * suffix(h + lag - i) for i in range(e, h))
    site_weight = upper(h) * suffix(lag) if h >= e else 0
    child_den = n - 2 * negative * site_weight
    # When the parent of the sibling is still possible, at lag ten only C can be lost.
    parent_den = n - (1 if lag == 10 else 2) * negative * site_weight
    assert parent_den >= child_den > 0
    return (
        Fraction(site_weight, parent_den),
        Fraction(upper(h + 1) * upper(lag - 1), child_den)
        if lag
        else Fraction(upper(h + 1), 2 * child_den),
    )


def sweep():
    # Denominators in order of: no final query, then a negative final query.
    targets = {
        (10, 10): (511, 255, 510, 255),
        (10, 11): (1023, 511, 1021, 511),
        (10, 0): (1024, 1024, 1022, 1024),
        (9, 10): (255, 127, 254, 127),
        (9, 11): (511, 255, 509, 255),
        (9, 0): (512, 512, 510, 512),
    }
    total = 0
    for (group, base), expected in targets.items():
        peak = [Fraction(0)] * 4
        for b in (0, 4, 5, 6) if group == 10 else (0,):
            e = 11 if b else group
            for lag in range(11, 46) if base == 11 else (base,):
                for h in range(b, 46 + b - lag):
                    vals = rates(b, e, h, lag, False) + rates(b, e, h, lag, True)
                    peak = [max(u, v) for u, v in zip(peak, vals, strict=True)]
                    if group == 10 and (b or h != 10):
                        assert vals[2] <= Fraction(1, expected[0])
                    total += 1
        assert peak == [Fraction(1, x) for x in expected]
        print("Group", group, "lag", base, "denominators", *expected)
    assert total == 3560
    return total


def sample(j, free):
    """20 and 21 give lag ten and eleven. The third example has an extra unpinned owner."""
    if j == 20:
        # Absolute 22-bit prefixes of the three marked helpers and the H witness.
        paths = [514, 1538 if free else 3587, 1537, 2 << 10]
        if free:
            paths.append(3 << 10)
        index = 4 if free else 1
        shift = 24
    else:
        assert j == 21 and not free
        paths = [3074, 0, 6146, 2 << 11]
        index, shift = 2, 23
    target = route(0, 1027 << 34, 46)
    helpers = [route(0, w << shift, 46) for w in paths] + [target]
    return target, helpers, index


def full_example(j, free):
    target, helpers, index = sample(j, free)
    positions, sibling = target
    for a, (age, x) in enumerate(((0, 0), (1, 1), (1, 2))):
        assert positions[j + 1] == (2 * positions[j]) % N
        site = helpers[a][0][j + 1 + age]
        assert ((sibling[j] << age) + (1 << age) - 1 - site) % N == 1024 + x
    assert helpers[-1] == target  # same terminal word as the target as well
    words = words_for("middle", 1445)
    high = (0, 1, 3, 8)
    last = (1, 1, 3, 7)
    loss = (0, 1, 4, 7) if j == 20 else (0, 0, 4, 8)
    assert all(w in words for w in (high, last, loss))
    ranks = [False] * 44
    for block, v, u in ((2, high, last), (5, last if j == 20 else high, loss)):
        ranks[4 * block : 4 * block + 4] = [a > b for a, b in zip(v, u, strict=True)]
    assert [t for t, bad in enumerate(ranks) if bad] == [11, j]
    # Other digits agree. Only the final (center) helper has the two rank losses.
    hits = {pos[46] for pos, _ in helpers}
    for t in reversed(range(46)):
        sent = {s[t] for _, s in helpers}
        if t < 44:

            def resolves(a):
                pos, s = helpers[a]
                return pos[t + 1] == sibling[t] or (
                    s[t] == sibling[t] and (a < len(helpers) - 1 or not ranks[t])
                )

            direct = any(resolves(a) for a in range(len(helpers)))
            pair = children({sibling[t]}) <= children(
                {pos[t + 1] for pos, _ in helpers}
            )
            assert direct == (t not in (11, j))
            if t == 11:
                assert pair
            if t == j:
                assert not pair
            if j + 3 <= t + 10 and t < j:
                assert resolves(len(helpers) - 1)
            if t in (11, j):
                assert sibling[t] in hits
        reach = hits | sent
        hits = {x for x in range(N) if step(x, 0) in reach and step(x, 1) in reach}
    return target, helpers, index


def sharp(j, free):
    target, helpers, index = full_example(j, free)
    pos, sibling = target
    lag = 0 if free else j + 2 - 12
    pin_site = None if free else helpers[index][0][12 + lag]
    # Center through date 1, off at 2 fixes start and first two turns at zero.
    logs = Counter()
    for r in range(1024):
        if lag and (pin_site - (r << lag)) % N >= (1 << lag):
            continue
        p, s = route(0, r, 12)
        center = tuple(x == y for x, y in zip(p, pos))
        resolved = tuple(sibling[t] in (s[t], p[t + 1]) for t in range(12))
        assert center == (True, True) + (False,) * 11 and center == resolved + (False,)
        reply = tuple(sorted(children({r}) & children({sibling[11]})))
        parent = sibling[12] in children({r})
        assert parent == (r == 3)
        logs[reply, parent] += 1
    assert helpers[index][0][12] == 3 and logs[(), True] == 1
    before = logs.total()
    after = logs[(), True] + logs[(), False]
    assert (before, after) == {10: (511, 510), 11: (1023, 1021), 0: (1024, 1022)}[lag]
    return lag, before, after


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Early states", delay())
    print("Lag ten", lag_ten())
    print("Rate rows", sweep())
    for j, free in ((20, False), (21, False), (20, True)):
        print("Sharp example, lag, before, after", *sharp(j, free))
