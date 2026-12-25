"""Audit which local tests a forced departure and its cold partner can supply."""
from collections import Counter
from itertools import product


def step(x, bit):
    return (2 * x + bit) % 2049


def paths():
    starts = Counter()
    witnesses = Counter()
    pairs = 0
    words = tuple(product((0, 1), repeat=4))
    for target in words:
        y = [0]
        direct = []
        cold = []
        hot = []
        for bit in target:
            sibling = step(y[-1], 1 - bit)
            y.append(step(y[-1], bit))
            direct.append({x for x in range(2049) if sibling in (step(x, 0), step(x, 1))})
            # Compute actual alternate parents by the two child tests.
            for beta, out in ((1 - bit, cold), (bit, hot)):
                child = step(sibling, beta)
                site, = (x for x in range(2049) if x != sibling and child in (step(x, 0), step(x, 1)))
                out.append(site)
        for initial, turns in product(range(2049), words):
            x = [initial]
            for bit in turns:
                x.append(step(x[-1], bit))
            hits = sum(1 << d for d in range(4) if x[d] in direct[d])
            c = sum(1 << d for d in range(4) if x[d + 1] == cold[d])
            h = sum(1 << d for d in range(4) if x[d + 1] == hot[d])
            if c:
                assert c.bit_count() == 1 and not (h or hits)
                assert initial != 0 and x[4] != y[4]
                pairs += 1
            # Every lost resolution has a stay at d in the reference experiment.
            # For this loop consider each prefix ending with such a stay.
            for d in range(4):
                if x[d] != y[d] or x[d + 1] != y[d + 1]:
                    continue
                # Replace that stay with a departure. Check every possible
                # completion of the forced path, even if the pin fixes one.
                for tail in product((0, 1), repeat=3 - d):
                    site = step(x[d], 1 - target[d])
                    assert site not in (cold[d], hot[d], y[d + 1])
                    for j, bit in enumerate(tail, d + 1):
                        assert site not in direct[j]
                        site = step(site, bit)
                        assert site not in (cold[j], hot[j], y[j + 1])
                pre = (1 << d) - 1
                assert not c & pre
                if initial == 0:
                    u = -1
                    assert not h & pre
                else:
                    u, = (i for i in range(d) if x[i] != y[i] and x[i + 1] == y[i + 1])
                    assert not hits & ((2 << u) - 1)
                    assert not h & pre & ~(1 << (u - 1) if u else 0)
                    if h & pre:
                        assert target[u - 1] != target[u]
                        witnesses[d, u] += 1
                starts[d, u] += 1
    return starts, witnesses, pairs


def masks():
    # Choose any subset of lost hits and one possible source for each.
    # An entrant at u may also supply the hot site on u-1.
    options = [[None, (-1, False)] + [(u, hot) for u in range(d)
               for hot in ((False, True) if u else (False,))] for d in range(4)]
    checks = Counter()
    for initial, chosen in product(range(16), product(*options)):
        paid = initial
        removed = 0
        for d in reversed(range(4)):
            if paid >> d & 1 or chosen[d] is None:
                continue
            u, hot = chosen[d]
            removed |= 1 << d
            paid |= (2 << d) - (1 if u == -1 else 2 << u)
            if hot:
                paid |= 1 << (u - 1)
        for d, source in enumerate(chosen):
            if source is None:
                continue
            assert paid >> d & 1
            if removed >> d & 1:
                u, hot = source
                assert all(paid >> i & 1 for i in range(u + 1, d + 1))
                if hot:
                    assert paid >> (u - 1) & 1
        checks[removed.bit_count()] += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    starts, witnesses, cold = paths()
    checked = masks()
    assert sum(starts.values()) == 512 and sum(witnesses.values()) == 80 and cold == 1024
    assert checked == {0: 576, 1: 1968, 2: 754, 3: 61, 4: 1}
    print("paths", 2049 * 16 * 16, "mask cases", sum(checked.values()))
    print("cuts", sorted(starts.items()))
    print("hot", sorted(witnesses.items()), "cold", cold)
    print("day masks by removed count", sorted(checked.items()))
