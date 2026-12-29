"""First sibling positions and the cost of possible boundary reuse."""

from fractions import Fraction as Q
from functools import cache
from math import lcm

from Uniform2754WorkerThreeEarlySieve import FAR, NEAR, T, WIDTH, sites

MOD = 2049


def reaches(age, x, n):
    # Frame at slot j with target bit 1. The first sibling is on the left.
    d = n - age - 1
    assert 1 <= d <= 10
    return range((2 * x - 1) << (d - 1), (2 * x + 1) << (d - 1))


def overlaps():
    tested = 0
    for i in range(9):
        r = 1 << i
        for word in range(2 * r):
            # The next i+1 bits, including the turn at the contact.
            u = r + word // 2
            contacts = {u + word % 2: ("A", i + 1), u + 1 - word % 2: ("D", i + 1)}
            if i:
                contacts[u + (2 if u % 2 == 0 else -1)] = ("O", i)
            for t in range(1, i):
                w = 1 << (i - t - 1)
                a = 4 * w * (u // (4 * w)) + 3 * w * (1 - (u // (2 * w)) % 2)
                for x in range(a, a + w + 1):
                    assert x not in contacts
                    contacts[x] = ("X", t)
            assert min(contacts) >= r and max(contacts) <= 2 * r
            first = i + 2 - word.bit_length()
            kind = (
                "A"
                if word == 0
                else "D"
                if first == i + 1
                else "O"
                if first == i
                else "X"
            )
            assert contacts[r] == (kind, min(i + 1, first))
            tested += 1
    return tested


def patterns(triple):
    choices = [v for v in sites() if v[2] < 3 or v[3] in (0, 1 << v[2])]

    def extend(prefix):
        if not triple or (
            len(prefix) == 3
            and prefix[0][0] == 0
            and prefix[-1][1] == WIDTH
            and all(l[1] >= r[0] for l, r in zip(prefix, prefix[1:]))
        ):
            yield prefix
        if triple and len(prefix) >= 3:
            return
        for v in choices:
            a, b, i, _ = v
            if prefix:
                if a <= prefix[-1][0] or b <= prefix[-1][1]:
                    continue
                if len(prefix) >= 2 and a <= prefix[-2][1]:
                    continue
                if i == 0 and prefix[0][2] == 0:
                    continue
            yield from extend(prefix + (v,))

    return tuple(extend(()))


def discounted(age, x, triple):
    if triple:
        return Q(1)
    if x == 0:
        return min(Q(1), Q(FAR, (1 << (age + 2)) - 1))
    if x == 1 << age:
        return min(Q(1), Q(NEAR, (1 << (age + 1)) - 1))
    return Q(1)


@cache
def direct(triple):
    # Scan all residues, grouped by the list of incident intervals.
    ps = patterns(triple)
    if triple:
        assert len(ps) == 3
    return scan(ps, lambda i, x: discounted(i, x, triple))


def scan(ps, discount):
    arcs = sorted(set(v for P in ps for v in P))
    costs = [Q(0)] * 20
    for n in range(10, 17):
        bypoint = [0] * MOD
        value = {}
        for j, (_, _, i, x) in enumerate(arcs):
            d = n - i - 1
            if d > 10:
                continue
            value[j] = ((1 << (11 - d)) - 1) * discount(i, x)
            for z in reaches(i, x, n):
                bypoint[z % MOD] |= 1 << j
        if not value:
            continue
        den = lcm(*(x.denominator for x in value.values()))
        units = {v: int(den * value.get(j, 0)) for j, v in enumerate(arcs)}
        desc = {v: 1 << j for j, v in enumerate(arcs)}
        hits = set(bypoint[1536:] if n == 10 else bypoint)
        num = max(
            sum(units[v] for v in p if bits & desc[v]) for bits in hits for p in ps
        )
        costs[n] = Q(num, den)
    return tuple(costs)


def interior():
    ans = [Q(0)] * 20
    for n in range(10, 20):
        if n > 10:
            ans[n] = Q((1 << max(n - 12, 0)) * ((1 << (20 - n)) - 1), 511)
        for i in range(3, 9):
            d = n - 1 - i
            if d > 10:
                continue
            counts = [0] * MOD
            for x in range(1, 1 << i):
                for v in reaches(i, x, n):
                    counts[v % MOD] += 1
            mult = max(counts[1536:] if n == 10 else counts)
            assert mult * ((1 << (11 - d)) - 1) <= ans[n] * ((1 << (i + 1)) - 1)
    return tuple(ans)


@cache
def allowances(triple):
    gross = list(direct(triple))
    if not triple:
        gross = [a + T * v for a, v in zip(gross, interior(), strict=True)]
    # At most one compulsory A can take the non-arrival bit. Account
    # for its extra exit at the only possible lag for each near age.
    for n in range(12, 14 if triple else 18):
        gross[n] += 1
    return tuple(gross)
