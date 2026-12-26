"""Check the day j+10 left-endpoint rule and the older pending children.

This checks the geometric and finite identities in the accompanying paper.
It does not evaluate or assume a price for a future pending site.
"""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreePending import N, children, step, words_for


def band(m):
    return {x % N for x in range(1 << m, 2 << m)}


def parents():
    """Compare the two parent descriptions for every site in the ring."""
    checks = 0
    for m in range(1, 12):
        start = 1 << (m - 1)
        prev, cur = band(m - 1), band(m)
        assert children(prev) == cur and len(cur) == 2 * len(prev)
        exterior = {(1024 + v) % N: v for v in range(start, 2 * start + 1)}
        assert len(exterior) == start + 1 and prev.isdisjoint(exterior)
        for x in range(N):
            hits = children({x}) & cur
            if x in prev:
                assert len(hits) == 2
            elif x in exterior:
                v = exterior[x]
                assert hits == {
                    z % N for z in (2 * v - 1, 2 * v) if 2 * start <= z < 4 * start
                }
            else:
                assert not hits
            checks += 1
    assert len(band(12)) < 2 * len(band(11))
    return checks


def short_pins():
    """Unfold all prefixes before a short pin and all relevant forward sites."""
    levels = [band(m) for m in range(12)]
    tiles = paths = 0
    for i in range(9):
        for x in range((1 << i) + 1):
            tiles += 1
            base = {1024 + x}
            sites = base
            for m in range(i, 0, -1):
                # Any inverse of the next step that reaches a retained site.
                sites = {((y - b) * 1025) % N for y in sites for b in (0, 1)}
                assert children(sites).isdisjoint(levels[m])
                paths += len(sites)
            assert sites.isdisjoint(levels[0])
            sites = base
            for m in range(i + 1, 11):
                sites = children(sites)
                reach = sites & levels[m]
                if x == 1 << i and m == i + 1:
                    assert reach == {1 << m}
                    # The other child stays below the band. The one in the
                    # band is now a visit, covered by the parent test above.
                    sites -= reach
                elif x == 0 and m == 10:
                    assert reach == set(range(N - (1 << (9 - i)), 2048))
                else:
                    assert not reach
    assert (tiles, paths) == (520, 174744)
    return tiles, paths


def left_pairs():
    """Compare step-by-step last children with the interval formula."""
    count = 0
    for i in range(9):
        extent = 1 << (10 - i)
        first = N - extent // 2
        pairs = []
        for u in range(extent):
            site = 1024
            for shift in range(9 - i, 0, -1):
                site = step(site, (u >> shift) & 1)
            pair = step(site, u & 1), step(site, 1 - (u & 1))
            assert pair == ((first + u) % N, (first + (u ^ 1)) % N)
            pairs.append(pair)
        for y in range(1024, 2048):
            sibling = y ^ 1
            hits = [0, 0, 0]
            for u, (visit, send) in enumerate(pairs):
                tests = (visit == sibling, send == sibling, visit == y)
                assert sum(tests) <= 1
                for d, yes in enumerate(tests):
                    hits[d] += yes
                if visit >= 1024 and send >= 1024:
                    assert visit // 2 != send // 2
                count += 1
            assert hits == [int(sibling >= first)] * 2 + [int(y >= first)]
    assert count == 2093056
    return count


def envelope():
    """Check the positive parts for every subset of atoms and small prices."""
    count = 0
    for height in range(1, 9):
        cap = 1 << (10 - height)
        for i in range(height + 1):
            d = 1 << (10 - i)
            for x, y, z in product(range(5), repeat=3):
                barrier = 2 * max(0, y - x) + max(0, z - x)
                for v, s, e in product((0, 1), repeat=3):
                    cost = (d - v - s - e) * x + (v + s) * y + e * z
                    assert cap * cost <= d * (cap * x + barrier)
                    count += 1
    assert count == 44000
    return count


def route(start, prefix, days):
    sites = [start]
    sent = []
    for t in range(days):
        b = (prefix >> (days - t - 1)) & 1
        sent.append(step(sites[-1], 1 - b))
        sites.append(step(sites[-1], b))
    return sites, sent


def example():
    # k=0, j=9, t=19, with two children of earlier requirements at 770,771.
    target, sibling = route(0, 1538, 20)
    middle, right = (route(0, x << 9, 20) for x in (1025, 1026))
    center = target, sibling
    assert target[10] == 1 and sibling[9] == 0
    assert (target[20], sibling[19]) == (1538, 1539)
    words = words_for("middle", 1445)
    top, fail9, fail17_19 = (0, 1, 3, 8), (0, 0, 4, 8), (0, 0, 5, 7)
    assert all(v in words for v in (top, fail9, fail17_19))
    # Other blocks use identical legal words. Only comparisons enter the test.
    lower = [False] * 20
    for b, w in ((2, fail9), (4, fail17_19)):
        lower[4 * b : 4 * b + 4] = [a < y for a, y in zip(w, top, strict=True)]
    assert [i for i, bad in enumerate(lower) if bad] == [9, 17, 19]
    outcomes = Counter()
    histories = set()
    for u in range(1024):
        left = route(1, u, 20)
        helpers = (left, middle, right, center)
        assert left[0][10] == 1024 and middle[0][11] == 1025 and right[0][11] == 1026
        pending = set()
        history = []
        for t in range(20):
            resolved = tuple(
                pos[t + 1] == sibling[t]
                or (sent[t] == sibling[t] and (a != 3 or not lower[t]))
                for a, (pos, sent) in enumerate(helpers)
            )
            on = tuple(pos[t] == target[t] for pos, _ in helpers)
            old = children(pending)
            supplied = tuple(children({pos[t]}) for pos, _ in helpers)
            answers = tuple(tuple(sorted(old & h)) for h in supplied)
            if t <= 9:
                need = children({sibling[t]})
                probes = tuple(
                    tuple(sorted(need & children({p[t + 1]}))) for p, _ in helpers
                )
                if t == 9:
                    assert not any(resolved) and not need <= set().union(*probes)
                else:
                    assert resolved[-1]
            else:
                probes = ()
            if t < 19:
                history.append((on, resolved, probes, answers))
            else:
                histories.add(tuple(history) + (on,))
                assert pending == {770, 771} and old == {1540, 1541, 1542, 1543}
                assert old.isdisjoint(set().union(*supplied[1:]))
                assert (any(resolved), 1540 in supplied[0]) == (u in (2, 3),) * 2
                if u in (4, 5):
                    assert old & supplied[0] == {1541, 1542}
                outcomes[any(resolved), len(old & supplied[0])] += 1
            pending = old - set().union(*supplied)
            if t > 9 and not any(resolved):
                pending.add(sibling[t])
    assert len(histories) == 1
    assert outcomes == {(False, 0): 1018, (False, 1): 2, (False, 2): 2, (True, 1): 2}
    return outcomes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Ring parents", parents())
    print("Pins and inverse sites", *short_pins())
    print("Last children", left_pairs())
    print("Mixture checks", envelope())
    print("Example", sorted(example().items()))
