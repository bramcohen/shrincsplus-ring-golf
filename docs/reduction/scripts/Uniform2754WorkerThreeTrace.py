"""Exact checks for WorkerThreeTrace, Python 3.11+. No service data needed."""

from fractions import Fraction as F
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

one = F(1)
f = one / 2**128
c = F(2**59 + 131, 131 * 2**179)
u = 2 * f
bad = one / 2**160
alpha = F(
    1142841012847415678654178004768426375340788231271722793819633422784165926963513615,
    47494822614154711733237666538606352315884010459159615704532141343985486052630763800049934,
)
weak_limit = F(33252044, 10**12)


def floor_decimal(x, places):
    a, b = divmod(x * 10**places // 1, 10**places)
    return f"{a}.{b:0{places}d}"


def weights():
    # Alias29ExternalRefined.strongRatio. The four reciprocals bound the
    # four ways to miss a strong cutoff, with intersections left in.
    assert alpha == sum(
        one / d
        for d in (
            38392616748860268407734417364316382778044350607805303,
            2399387541375969957,
            12364470614,
            41698711,
        )
    )
    assert 0 < bad < alpha < F(24063, 10**12)
    assert 1381 * alpha < weak_limit < 1382 * alpha
    assert 10**6 * (weak_limit - alpha) > F(33227981566, 10**9)
    assert alpha / (1 - bad) < weak_limit
    print("non-strong ppm down", floor_decimal(10**6 * alpha, 12))
    print("allowed weak ppm", floor_decimal(10**6 * weak_limit, 6))
    print("extra ppm down", floor_decimal(10**6 * (weak_limit - alpha), 9))
    print("ratio down", floor_decimal(weak_limit / alpha, 6))

    # From Threshold §6. Recompute the asymptotic coefficient directly.
    z1, z3 = 5 * 960 + 6 * 32, 5 * 312 + 6 * 100
    z = 2**18 * z1 * z3 - 36 * 614407 - 512 * 36 * 82 - 512 * z1 * 6 * 2
    assert z > 0
    p = F((2**40 + 2**31 + 2**20) * 36, z * 1024)
    h = (2**18 * 32 * 100 * 128 * p**8 + one / 2**19) / 2 + one / 2**40
    half = c * (h + F(3, 2**25))
    bias = 1 + one / 2**80
    lam = (1 / ((1 + one / 2**106) * bias) - half / u) / (1 + F(5, 2**24))
    rounded = F(999933500334, 10**12)
    assert F(99, 100) < lam < rounded
    debit = 17 * f**2 + 4 * one / 2**272
    factor = 1 + one / 2**42
    reverse = 1 / ((1 - 131 * one / 2**64) ** 21549 * (1 - f))
    assert bias <= reverse * bias < factor
    slack = 1 - factor * ((1 + 2 * weak_limit) * rounded + debit / u)
    assert slack > F(27226, 10**17)
    assert 2 * one / 2**132 + factor * (bad + one / 2**348) < 2 * u
    print("slope slack down", floor_decimal(slack, 17))

    transfer_checks()


def transfer_checks():
    # Key types are strong, weak and unusable. Each unit can be omitted
    # or sent to a strong or weak game. Exhaust the independent assignments
    # before comparing them with the bounds on the two column masses.
    cases = 0
    forced = 0
    impossible = 0
    for s, w, b in ((4, 2, 1), (2, 0, 3), (0, 3, 0), (5, 0, 0)):
        keys = "S" * s + "W" * w + "B" * b
        best = {}
        matched = set()
        for labels in product("-SW", repeat=len(keys)):
            totals = labels.count("S"), labels.count("W")
            pairs = list(zip(keys, labels, strict=True))
            delta = pairs.count(("S", "W"))
            best[totals] = min(delta, best.get(totals, len(keys)))
            if all(label == "-" or label == key for key, label in pairs):
                matched.add(totals)
        for ms, mw in product(range(len(keys) + 2), repeat=2):
            target = ms, mw
            cases += 1
            assert (target in matched) == (ms <= s and mw <= w)
            if ms + mw > len(keys):
                assert target not in best
                impossible += 1
                continue
            assert best[target] == max(0, mw - w - b)
            forced += best[target] > 0
    assert 0 < forced < cases and 0 < impossible < cases
    # At the actual coefficients, an arbitrarily small extra transfer
    # across a tight boundary can exhaust the stated weak-mass allowance.
    capacity = weak_limit - alpha
    weights = (1 - alpha, alpha - bad, bad)
    assert min(weights) > 0 and sum(weights) == 1
    for extra in (-bad, 0, bad):
        delta = capacity + extra
        assert 0 < delta <= weights[0]
        flow = ((weights[0] - delta, delta), (0, weights[1]), (0, weights[2]))
        assert tuple(map(sum, flow)) == weights
        strong, weak = map(sum, zip(*flow))
        assert strong + weak == 1
        assert (weak <= weak_limit) == (extra <= 0)
    print("tier transfer targets", cases, "forced", forced, "infeasible", impossible)


m = F((2**64 + 130) // 131, 2**185)
cap = m / (1 - 24 * m)
C = one / (131 * 2**121) + one / 2**185
V = one / (135 * 2**121) + one / 2**185
M = 2 * C
P = 131 * 2**121 - 33
b2 = one / (131 * 2**119) + one / 2**183
b3 = (1 + one / 2**129) / (2**128 // 5)


def rows():
    assert 0 < m <= cap <= f < c < 1 and 2 * cap <= c
    assert b2 == 2 * M and 0 < b3 < 1
    single = {
        "free": (0, 0),
        "ring": (cap, m),
        "quarter": (m, m),
        "root": (0, 2 * m),
        "matching": (0, M),
        "selector": (0, F(128070, 2**144)),
        "half": (f, 0),
        "guard": (f, V),
        "wide": (V, C),
        "ordinary": (C, C),
        "field": (one / P, C),
    }
    for a, b in single.values():
        assert 0 <= a <= f and 0 <= b and a + b <= c
    for k, b in ((2, b2), (3, b3)):
        assert 0 <= b <= 1 - (1 - c) ** k
    print("ordinary rows", len(single), "grouped rows", 2)
    return tuple((1, F(a), F(b)) for a, b in single.values()) + (
        (0, F(0), F(0)),
        (2, F(0), b2),
        (3, F(0), b3),
    )


def meter(x, actions):
    # Abstract reserve test. A player choosing a different legal action
    # after either outcome is allowed all continuation values below.
    r = 1 - x + f
    assert 0 < r <= 1
    actions = actions + ((1, F(0), x), (1, f, x - f))
    checks = 0

    def reserve(n, hit):
        return n * f + 1 - (0 if hit else r**n)

    @cache
    def value(ticks, tokens, hit):
        nonlocal checks
        best = F(hit)
        if ticks:
            for k, a, b in actions:
                if k > 1 + tokens:
                    continue
                assert 0 <= a <= k * f and a + b <= k * f + 1 - r**k
                left = tokens + 1 - k
                yes = value(ticks - 1, left, True)
                no = value(ticks - 1, left, hit)
                expected = a + b * yes + (1 - b) * no
                assert expected <= reserve(ticks + tokens, hit)
                best = max(best, expected)
                checks += 1
        assert best <= reserve(ticks + tokens, hit)
        if not tokens:
            # One admissible abstract action attains equality each time.
            assert best == reserve(ticks, hit)
        return best

    for n, hit in product(range(10), (False, True)):
        value(n, 0, hit)
    return checks


def mixture():
    # Finite classes of different sizes, with an intentionally shared table.
    # Check every singleton test before doing an example payoff sum.
    classes = ((0, 1, 2), (1, 3))
    weights = (F(1, 5), F(2, 3))
    assert sum(weights) < 1 and weights[0] / 3 != weights[1] / 2
    starts = (F(2, 3), F(1, 3))
    digest = (F(1, 4), F(3, 4))
    atoms = {}
    for j, S in enumerate(classes):
        for t in S:
            for r, h, d in product(range(2), repeat=3):
                atoms[j, t, r, h, d] = weights[j] * starts[r] * digest[h] / (2 * len(S))
    assert sum(atoms.values()) == sum(weights)

    def score(j, t, r, h, d):
        return F((j + 2 * t + 3 * r + 5 * h + 7 * d) % 11, 10)

    nested = F(0)
    for j, S in enumerate(classes):
        for r, h, d in product(range(2), repeat=3):
            mass = sum(atoms[j, t, r, h, d] for t in S)
            for t in S:
                assert atoms[j, t, r, h, d] == mass / len(S)
            nested += mass * sum(score(j, t, r, h, d) for t in S) / len(S)
    assert nested == sum(p * score(*key) for key, p in atoms.items())
    # A two by two T,tape matrix. Both marginals are uniform, all four
    # atoms have positive mass, but a fixed-tape average can be wrong.
    tilted = ((F(3, 8), F(1, 8)), (F(1, 8), F(3, 8)))
    assert all(sum(x) == F(1, 2) for x in (*tilted, *zip(*tilted)))
    assert sum(tilted[i][i] for i in range(2)) == F(3, 4)
    for d in range(2):
        assert sum(t == d for t in range(2)) == 1
        assert tilted[d][d] > sum(row[d] for row in tilted) / 2
    print("mixture atoms", len(atoms), "mean", nested)


def negatives():
    # Arithmetic and order-of-averaging guardrails on abstract numbers.
    truths = (
        # The weaker schedule can have too much weight after normalization.
        alpha / (1000 * alpha) > weak_limit,
        # No pointwise rebate for a group without its earlier positions.
        b2 > c,
        b3 > 1 - (1 - c) ** 2,
        # A quarter substitution cannot be added to the old ceiling.
        cap + m > f,
        # An exterior fee cannot be charged again on a local step.
        cap + f > f,
        # Two independent unions cannot each use the entire same budget.
        2 * (f + V) > c,
        # A prepaid tick cannot be used a second time for a positive fee.
        b2 + f > 2 * c,
        # A post-observation row choice can have a smaller average.
        sum(map(min, ((0, 1), (1, 0)))) < min(map(sum, ((0, 1), (1, 0)))),
    )
    assert all(truths)
    print("order and debit checks", len(truths))


if __name__ == "__main__":
    weights()
    mixture()
    actions = rows()
    print(
        "adaptive transitions",
        sum(meter(x, actions) for x in (c, 2 * f, (1 + c) / 2, one)),
    )
    negatives()
