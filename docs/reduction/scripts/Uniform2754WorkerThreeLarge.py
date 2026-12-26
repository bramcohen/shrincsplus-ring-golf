"""Direct high-load bill for Uniform2754WorkerThreeLarge.md.

Run with assertions enabled in the public checkout. All weights already
include the unit cap. No fitted cells, grouped loads or saved prefix data.
"""

import argparse
import hashlib
import sys
import tempfile
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeDeep as deep
import Uniform2754WorkerThreeEarly as early
import Uniform2754WorkerThreeEarlyArcs as arcs
import Uniform2754WorkerThreeGuard as guard

fold = deep.fold
sieve = early.sieve
blocks = early.blocks
UNIT = 2048


def caps():
    # Beyond date 46 extend the terminal set formally. A starting set of
    # q terminal sites contributes at most q times the extension length.
    count = 0
    for q in range(29, 46):
        k = sieve.known(q)
        assert k[46] == q
        for j in range(26, 36):
            for h, bound in enumerate(sieve.caps(q), 2):
                start = j + 10
                steps = min(h, 46 - start)
                last = k[start + steps]
                loss = last + q * ((1 << steps) - 1)
                assert loss << (h - steps) <= bound
                count += 1
    assert count == 850
    print("Gap caps", count)


def at_nine(triple):
    # With target in [256,511] only the far endpoint can supply
    # a noncenter guard head. The small list has no endpoints.
    heads = {
        (t + sign * z) % arcs.MOD
        for t in range(256, 512)
        for sign in (-1, 1)
        for z in (512, 513, 1024)
    }
    high = F(0)
    count = 0
    for i in range(9):
        d = 8 - i
        for x in range((1 << i) + 1):
            if i >= 6 and x in (0, 1 << i):
                continue
            count += 1
            targets = arcs.reaches(i, x, 9) if d else (1024 + x,)
            if any(y % arcs.MOD in heads for y in targets):
                assert x == 0 and i <= 5
                if not triple or i <= 1:
                    value = ((1 << (11 - d)) - 1) * arcs.discounted(i, x, triple)
                    high = max(high, value)
    assert count == 514 and high == (15 if triple else F(403, 15))
    return high


@cache
def direct(n, triple):
    assert n in (9, 10)
    if n == 9:
        return at_nine(triple)
    # At n=10 use all residues for the guard.
    families = arcs.patterns(triple)
    assert len(families) == (3 if triple else 479)
    values = {}
    hits = [set() for _ in range(arcs.MOD)]
    for site in set().union(*families):
        _, _, i, x = site
        d = n - 1 - i
        assert 1 <= d <= 10
        values[site] = ((1 << (11 - d)) - 1) * arcs.discounted(i, x, triple)
        for y in arcs.reaches(i, x, n):
            hits[y % arcs.MOD].add(site)
    # Group residues only when their entire sets of incident sites agree.
    return max(
        sum(values[s] for s in family if s in incident)
        for incident in set(map(frozenset, hits))
        for family in families
    )


@cache
def interior(n):
    assert n in (9, 10)
    if n == 9:
        return F(0)  # checked in at_nine
    rho = F(0)
    for i in range(3, 9):
        d = n - 1 - i
        gross = Counter()
        for x in range(1, 1 << i):
            for y in arcs.reaches(i, x, n):
                gross[y % arcs.MOD] += (1 << (11 - d)) - 1
        rho = max(rho, F(max(gross.values()), (1 << (i + 1)) - 1))
    assert rho == F(31, 15)
    return rho


@cache
def extra(j, triple):
    n = 44 - j
    if n <= 10:
        price = direct(n, triple) + (0 if triple else sieve.T * interior(n))
        return max(0, ceil(price - arcs.allowances(triple)[n]))
    # An immediate exit from a non-arriving compulsory A can have lag 9.
    # The existing +1 for lag 10 remains in the ordinary price.
    return 3 if n <= (12 if triple else 16) else 0


def check():
    caps()
    assert arcs.overlaps() == 1022 and sieve.T == 26
    assert (direct(10, True), direct(10, False)) == (10, 22)
    for j in (34, 35):
        n = 44 - j
        print(
            "Guard lag",
            n,
            "direct",
            direct(n, True),
            direct(n, False),
            "interior",
            interior(n),
        )
    for triple in (True, False):
        print(
            "Additional guard units",
            "triple" if triple else "other",
            *(extra(j, triple) for j in range(26, 36)),
        )


def middle_row(u, q, forward=False):
    if forward:
        import Uniform2754WorkerThreeEarlyCheck as independent

    sums = [0] * 10
    for triple in (True, False):
        previous = 0
        for e in blocks.EXITS:
            for j in range(26, 36):
                r, rates, g, costs, _, _ = early.prices.dated(u, q, e, j, triple)
                g = tuple(x + extra(j, triple) for x in g)
                assert 0 < min(g) <= max(g) < UNIT
                front = sieve.upper(q, r, 0, triple)
                if forward:
                    v = independent.advance(
                        u, q, j, previous, e, (rates, g, costs), front
                    )
                else:
                    v = blocks.bracket(u, q, j, e, previous, rates, g, costs, front)
                sums[j - 26] += v
            previous = e
    den = 1 if forward else u**q * blocks.ROUND
    return [F(x, den) for x in sums]


def first(weights):
    # Spill at the lower loads belongs to this part alone.
    early.check_sites()
    early.rates.check_transfers()
    digest = hashlib.sha256()
    costs = Counter()
    for q, u in sorted((q, u) for u, q in weights):
        price = early.low if q <= 45 else early.sweep.bound
        p = price(u, q, False)
        amount = ceil(weights[u, q] * p)
        assert 0 < p <= 1 and amount > 0
        costs[q >= 46] += amount
        digest.update(f"{u} {q} {p} {amount}\n".encode())
        print("Early", u, q, amount, flush=True)
    print("Early digest", digest.hexdigest())
    assert (
        digest.hexdigest()
        == "8fd4a57f5978504381c33a3a6f84b654cc9ff1c202e08a11fe270a67fcb3e1b5"
    )
    assert (costs[False], costs[True]) == (390492639, 5284316)
    return sum(costs.values())


def middle(weights, forward=False):
    early.check_sites()
    costs = Counter()
    digest = hashlib.sha256()
    rows = [(q, u) for u, q in weights if q <= 45]
    for q, u in sorted(rows):
        if forward and (u, q) != (16, 29):
            continue
        prices = middle_row(u, q, forward)
        assert len(prices) == 10 and all(0 < x <= 1 for x in prices)
        ticks = ceil(weights[u, q] * sum(prices))
        costs[u] += ticks
        digest.update(f"{u} {q} {ticks}\n".encode())
        print("Middle", u, q, ticks, flush=True)
    if not forward:
        assert len(rows) == 51
        print("Middle by width", *[costs[u] for u in deep.WIDTH])
        print("Middle digest", digest.hexdigest())
        assert (
            digest.hexdigest()
            == "d5ec7ff78fa35b26d7844ef996a6a8a3b10a494b9eef6d06d7aa5d8eff0bdf85"
        )
    else:
        assert sum(costs.values()) == 2380069
    return sum(costs.values())


def last(weights):
    # The True key indexes the last dates in the older row routines.
    # Here every row has its own physical weight, without load transfers.
    ws = {
        (True, k, q): weights[u, q]
        for k, u in enumerate(deep.WIDTH)
        for q in range(29, 46)
    }
    keys = [(k, q, j) for q in range(29, 46) for k in range(3) for j in range(36, 44)]
    requests = [guard.spec_for(key, ws) for key in keys]
    assert len(keys) == 408
    fold.validate_sources()
    fold.bounds(43)
    tables = {}
    for stop in (40, 44):
        table = guard.baskets(stop)
        for j in range(stop - 4, stop):
            tables[j] = stop, guard.centered(table, stop, j), guard.templates(j, stop)
    digest = hashlib.sha256()
    prices = hashlib.sha256()
    extra_cost = Counter()
    retained = Counter()
    with tempfile.TemporaryDirectory() as work:
        program = Path(work) / "prefix"
        fold.compile_program(program)
        fold.compare(program, centers=True)
        rows = fold.generate(program, requests, centers=True)
        for i, (key, spec, raw) in enumerate(zip(keys, requests, rows, strict=True), 1):
            k, q, j = key
            digest.update(raw.encode())
            states, error = guard.decode(spec, raw)
            stop, price, factors = tables[j]
            cells, _ = guard.price_row(
                stop, j, q, ws[True, k, q], states, error, price, factors
            )
            retained[j] += sum(cells)
            if j < 40:
                # Forget the center count to use the degree moments. Put
                # all the missing mass at (a,h,z)=(q,3,1), once.
                values = [0] * (8 * (q + 1))
                for _, a, h, z, value in states:
                    values[8 * a + 2 * h + z] += value
                values[-1] += 2 * error
                x = fold.moments(q, values)
                top = deep.complete(ws, key, x, [11])
                cells = (*cells, top)
                extra_cost[j] += top
            assert len(cells) == 9 and min(cells) >= 0
            prices.update((" ".join(map(str, (*key, *cells))) + "\n").encode())
            if i % 24 == 0:
                print("Joint rows", i, flush=True)
    for j in range(36, 44):
        print("End", j, retained[j], extra_cost[j])
    print("Joint digest", digest.hexdigest())
    print("Ceilings digest", prices.hexdigest())
    assert (
        digest.hexdigest()
        == "99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a"
    )
    assert (
        prices.hexdigest()
        == "f7eae39c6c3c10473ff8d3d6f143600ae3a8ea93353756c679bf6b27c37b9a06"
    )
    return sum(retained.values()) + sum(extra_cost.values())


def run(part):
    check()
    if part == "check":
        return
    weights = early.weights()
    if part == "forward":
        print("Forward", middle(weights, True))
        return
    total = 0
    for name, price in (("early", first), ("middle", middle), ("end", last)):
        if part in ("all", name):
            cost = price(weights)
            print(name, "ticks", cost, flush=True)
            total += cost
    if part == "all":
        print("D in µG", F(total, deep.T), "ticks", total)
        assert total == 520025277 and F(total, deep.T) < F("495.934751")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--part",
        default="all",
        choices=("all", "check", "early", "middle", "forward", "end"),
    )
    run(parser.parse_args().part)
