"""Check the pending-site projection and examples at the last two first-failure dates."""

import re
from collections import Counter
from itertools import product
from pathlib import Path

N = 2049
ALPHABET = Path(__file__).resolve().parents[3] / "src" / "Alias29Alphabet.lean"


def step(x, b):
    return (2 * x + b) % N


def children(sites):
    return {step(x, b) for x in sites for b in (0, 1)}


def local_truth_table():
    """On a small ring test *all* continuation sets containing every visit."""
    n = 5
    bits = range(1 << n)
    arcs = [[1 << ((2*x + b) % n) for b in range(2)] for x in range(n)]
    kids = []
    for q in bits:
        out = 0
        for x, (l, r) in enumerate(arcs):
            if q >> x & 1:
                out |= l | r
        kids.append(out)
    checks = collisions = 0
    roots = [0] + [1 << x for x in range(n)]
    for turns in product(range(4), repeat=n):
        visit = sent = supply = 0
        for flag, (l, r) in zip(turns, arcs, strict=True):
            if flag:
                supply |= l | r
            if flag & 1:
                visit |= l
                sent |= r
            if flag & 2:
                visit |= r
                sent |= l
        for after in bits:
            if visit & ~after:
                continue
            before = sum(1 << x for x, (l, r) in enumerate(arcs)
                         if not (l | r) & ~(after | sent))
            for q in bits:
                for root in roots:
                    if root & visit:
                        continue
                    direct = not (q & ~before or root & ~after)
                    new = (kids[q] & ~supply) | root
                    assert direct == ((new & ~after) == 0)
                    # Compare with mistakenly accepting a rank-free send at a fresh root.
                    wrong = (kids[q] | root) & ~supply
                    if root & kids[q] & sent and not direct and (wrong & ~after) == 0:
                        collisions += 1
                    checks += 1
    assert collisions
    return checks, collisions


def right_turns():
    """Reconstruct visits, send opportunities and entries from the actual two children."""
    count = 0
    for i in range(11):
        totals = Counter()
        for v in range(1 << i):
            for z, b in product((0, 1), repeat=2):
                distance = 1024 - v
                events = (step(distance, b) == 1-z, step(distance, 1-b) == 1-z,
                          step(distance, b) == z)
                assert events == (v == 0 and z == b == 1, v == 0 and z == 1 and b == 0,
                                  v == 0 and z == 0 and b == 1)
                for k, hit in enumerate(events):
                    totals[k] += int(hit)
                    totals[k, 1] += int(hit and b)
                count += 1
        assert [totals[k] for k in range(3)] == [1, 1, 1]
        assert [totals[k, 1] for k in range(3)] == [1, 0, 1]
    return count


def site(route, t):
    # The first t chronological turns are the high t bits. All starts are zero.
    return (route >> (46 - t)) % N


def other(route, t):
    return step(site(route, t), 1 - ((route >> (45 - t)) & 1))


def words_for(name, size):
    raw = int(re.search(rf"def {name} : Nat := (0x[\da-fA-F]+)", ALPHABET.read_text())[1], 16)
    return [tuple((raw >> (16*i + 4*j)) & 15 for j in range(4)) for i in range(size)]


def rank_pair(name, size, d):
    words = words_for(name, size)
    return next((v, u) for v in words for u in words
                if all((v[j] > u[j]) == (j == d) for j in range(4)))


def pinned_example(j, alias):
    """Build 46-turn tickets with no gratuitous visit to the day-43 sibling."""
    target = (1 << (45-j)) | 4
    s = other(target, 43)
    # First head and last head in the long trail are the same owner.
    tiles = ([(10, 0)] + [(i, 1) for i in range(10, -1, -1)]
             if alias else [(0, 0), (1, 1), (1, 2)])
    labels = list(range(len(tiles)))
    if alias:
        labels[0] = labels[-1]
    pins = {}
    l, r = -1, 0
    for a, (i, x) in zip(labels, tiles, strict=True):
        unit = 1 << (10-i)
        left, right = max(0, (2*x-1)*unit), min(2048, (2*x+1)*unit)
        assert 0 <= x <= 1 << i and l < left <= r < right
        l, r = r, right
        pins.setdefault(a, []).append((j+1+i, 1024+x))
    assert r == 2048
    marked = []
    for tests in pins.values():
        (t, y), *later = sorted(tests)
        if later:
            assert (t, y) == (j+1, 1025) and later == [(j+11, 1024)]
            t += 10
            y = (y << 10) | 512
        if (y >> (t - (j-4+1))) == 1:
            y += N  # use another lift to avoid a visit at j-4
        base = y << (44-t)
        u = next(w for w in range(1 << (44-t))
                 if (base+w-s) % N not in (0, 1025))
        route = (base + u) << 2
        assert all(site(route, a) == b for a, b in tests)
        marked.append(route)
    assert len(marked) == (11 if alias else 3)

    # A copy with four lower ordinary digits and the same terminal word.
    free = [target]
    for date in (j-4, 31):
        for offset in (1024, 1025):
            free.append(((other(target, date)+offset) % N) << (45-date))
    # Three other owners complete a depth-two repair at 43.
    for date, goal in ((44, s+1024), (45, 2*s+1025), (45, 2*s+1026)):
        lo = 1 << (date-j-1)
        lift = lo + (goal-lo) % N
        assert lo <= lift < 2*lo
        free.append(lift << (46-date))
    return target, marked, free


def compare(j, alias, reflect):
    target, marked, free = pinned_example(j, alias)
    flip = (1 << 46)-1 if reflect else 0
    target ^= flip
    helpers = [u ^ flip for u in marked + free]
    assert helpers[len(marked)] == target
    assert all(0 <= u < 1 << 46 for u in [target, *helpers])
    # Recheck the occupied sites in the actual frame, including after reflection.
    frame = other(target, j)
    tests = ([(10, 0)] + [(i, 1) for i in range(10, -1, -1)]
             if alias else [(0, 0), (1, 1), (1, 2)])
    labels = [*range(len(marked)), 0] if alias else range(len(marked))
    for (i, x), label in zip(tests, labels, strict=True):
        delta = site(helpers[label], j+1+i) - (frame << i)
        offset = (1 << i)-1-delta if reflect else delta
        assert offset % N == 1024+x
    # Using the same guard index on the copy supplies R, S and T.
    # Use index zero in every block without a prescribed rank loss.
    v = list(words_for("top", 1)[0] + words_for("second", 1)[0] +
             6 * words_for("middle", 1)[0] + 3 * words_for("last", 1)[0])
    u = v.copy()
    for t, name, size in ((j-4, "middle", 1445), (j, "middle", 1445),
                          (31, "middle", 1445), (43, "last", 2025)):
        start = t - t % 4
        v[start:start+4], u[start:start+4] = rank_pair(name, size, t % 4)
    assert len(u) == len(v) == 44
    visited = [{site(h, t) for h in helpers} for t in range(47)]
    sent = [{other(h, t) for h in helpers} for t in range(46)]
    supplied = [children(visited[t]) for t in range(46)]
    # Independent reference, working backward over the complete site space.
    joined = [None] * 47
    joined[46] = visited[46]
    for t in reversed(range(46)):
        reach = joined[t+1] | sent[t]
        joined[t] = {x for x in range(N) if step(x, 0) in reach and step(x, 1) in reach}
        assert visited[t] <= joined[t]
    pending = set()
    for t in range(46):
        assert pending <= joined[t]
        assert supplied[t] == visited[t+1] | sent[t]
        old = children(pending) - supplied[t]
        if t < 44:
            sibling = other(target, t)
            good = sibling in sent[t] and u[t] >= v[t]
            direct = sibling in visited[t+1] or good
            pair = children({sibling}) <= supplied[t+1]
            assert direct == (t not in (j-4, j, 31, 43))
            if t < j:
                assert direct or pair
                if j+(12 if alias else 3) <= t+10:
                    rest = helpers[len(marked):]
                    rest_hit = any(site(h, t+1) == sibling or
                                   (other(h, t) == sibling and u[t] >= v[t])
                                   for h in rest)
                    rest_pair = children({sibling}) <= children({site(h, t+1) for h in rest})
                    assert rest_hit or rest_pair
            if t == j:
                assert not direct and not pair
            if t > j and not direct:
                old.add(sibling)
            assert good or sibling in joined[t+1]
        pending = old
        assert len(pending) == int(t in (31, 43, 44))
    assert not pending
    return len(helpers)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    checks, collisions = local_truth_table()
    print("local tests", checks, "sensitive to root order", collisions)
    print("right turn cases", right_turns())
    for j in (26, 27):
        for alias in (False, True):
            for reflect in (False, True):
                n = compare(j, alias, reflect)
                print("j", j, "n", n, "reuse", int(alias), "reflected", int(reflect))
