"""First-pass checks for the four local rows at 2,752 bytes. Python 3.11+."""

import ast
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, isqrt
from pathlib import Path
import re
import subprocess

PIN = "42def88dbea789555e75762afc764b43ecb60fc9"
HERE = Path(__file__).resolve().parent


def source(path):
    return subprocess.check_output(["git", "-C", HERE, "show", PIN + ":" + path], text=True)


def generator(name):
    return ast.parse(source(f"generators/{name}_image_2752.py"))


def literal(tree, name):
    (expr,) = [a.value for a in tree.body if isinstance(a, ast.Assign)
               and len(a.targets) == 1 and getattr(a.targets[0], "id", None) == name]
    return ast.literal_eval(expr)


def lean(module):
    return source(f"src/{module}.lean")


def arrays(text, name):
    body = text.split("def " + name + " ", 1)[1].split("def ", 1)[0]
    return [list(map(int, row.split(","))) for row in re.findall(r"#v\[([\d, ]+)\]", body)]


def ht_shapes(offers):
    tree = generator("ht3")
    rows = literal(tree, "ROWS")
    leaves = literal(tree, "HT_N")
    bounds = lean("Uniform2752JoinTails")
    widths, moduli = arrays(bounds, "widths"), arrays(bounds, "moduli")
    assert leaves == (512, 992, 512, 412)
    assert len(rows) == 4 and len(widths) == len(moduli) == 3
    for i, n in enumerate(leaves[:3]):
        bands = rows[i]
        assert bands[-1][0] == 2 * n and bands[0][2] == offers[i + 1]
        nodes = {j: next((m, c) for end, m, c in bands if j < end)
                 for j in range(1, 2 * n)}
        charged = set()
        for j, (m, limit) in nodes.items():
            if j >= n:
                assert m == 0 and limit == (8, 3, 8)[i]
                continue
            d = j.bit_length() - 1
            a, b = nodes[2*j][1], nodes[2*j+1][1]
            assert a == b and 0 < limit <= a*b
            if m == 1:
                continue
            assert d < 8 and 2*j+1 < n
            assert (m, a, limit) == (moduli[i][d], widths[i][d+1], widths[i][d])
            charged.add((d, j - 2**d))
        expected = {(d, k) for d in range(8) for k in range(2**d)
                    if not (i == 1 and d == 7 and k >= 120)}
        assert charged == expected
        pairs = sum(comb(nodes[j][1], 2) for j in range(2, 2*n))
        assert Fraction(pairs, 2**119) < Fraction(1, 2**91)
        print(f"HT{i}: charged {len(charged)}, full {n - 1 - len(charged)}, pairs {pairs}")


def pair(i):
    w = isqrt(i)
    j = i - w*w
    return (w, j) if j < w else (j - w, w)


def owner_shapes(offers):
    tree = generator("owner")
    assert literal(tree, "OFFERS") == offers[0] == 722181
    # Extract the common rows and the three tails of profile without running the generator.
    (fn,) = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == "profile"]
    (expr,) = [s.value for s in fn.body if isinstance(s, ast.Return)]
    assert isinstance(expr.op, ast.Add) and expr.right.slice.id == "h"
    prefix, tails = ast.literal_eval(expr.left), ast.literal_eval(expr.right.value)
    text = lean("Uniform2754Shortage")
    prices = {(2**int(b), int(n), int(t)): Fraction(1023, 2**int(e))
              for b, n, t, e in re.findall(r": short (\d+) (\d+) (\d+) ≤ 1023 / 2 \^ (\d+)", text)}
    assert len(prices) == 8
    for h, half, cap, units in ((4, 25, 616, 39), (5, 17, 274, 17), (6, 15, 211, 27)):
        profile = prefix + tails[h]
        assert len(profile) == h and profile[-1] == (256, cap)
        target = offers[0]
        shortage, pairs = Fraction(), 0
        for d, (m, size) in enumerate(profile):
            assert m & (m-1) == 0 and 1 < m <= 512 and target <= size**2
            shortage += 2**d * prices[m, size, target]
            pairs += 2**(d+1) * comb(size, 2)
            target = size
        for d, size in ((h, half), (h+1, 5)):
            order = {pair(i) for i in range(target)}
            assert len(order) == target and all(max(x, y) < size for x, y in order)
            pairs += 8 * 2**(d+1) * comb(size, 2)
            target = size
        assert shortage == Fraction(1023 * units, 2**46)
        assert Fraction(pairs, 2**119) < Fraction(1, 2**91)
        assert shortage + Fraction(pairs, 2**119) <= Fraction(units, 2**36)
        print(f"owner {2**h}: units {units}, pairs {pairs}")


def alternating(left, right):
    # Yield on a match, keeping the partner cursor across the next request.
    used = [0, 0]
    for step in range(2 * len(left)):
        side = step % 2
        i = used[side]
        used[side] += 1
        for other in range(used[1-side]):
            a, b = (other, i) if side else (i, other)
            if left[a] == right[b]:
                yield (a, b), tuple(used)


def prefix_tests():
    checked = 0
    for n in range(1, 6):
        lists = tuple(product(range(2), repeat=n))
        for left, right in product(lists, repeat=2):
            expected = [(a, b) for a, b in product(range(n), repeat=2)
                        if left[a] == right[b]]
            expected.sort(key=lambda t: max(2*t[0], 2*t[1]+1)*n + min(t))
            got = list(alternating(left, right))
            assert [p for p, _ in got] == expected
            for (a, b), used in got:
                assert used == ((a+1, a) if a > b else (b+1, b+1))
            checked += len(expected) + 1
    print("first-list prefixes", checked)


def offer_exits():
    """Exercise the two first-pass root exits on the pinned signer instructions."""
    from contextlib import redirect_stdout
    from io import StringIO
    import sys

    sys.path.insert(0, str(HERE))
    from Uniform2754WorkerThreeSelection import Image, OFFER, RETURN, SEEK, frame, test_layout

    vm = Image(lean("SignImage2752"))
    exits = 0
    for k in (0, 1, 2, 4, 5, 6):
        for repeat in (False, True):
            with redirect_stdout(StringIO()):
                _, starts, _ = test_layout(k, vm)
            # Exercise the last offer with a local budget of two. Both inputs
            # match by residue. Only the repeated fixture has equal full values.
            control = vm.x[3]
            vm.put(control + 16, 2, 4)
            words = {}

            def reply(q):
                if q & 255 == 231 or q & 4095 == 1280:
                    modulus = 256  # owner menus
                else:
                    parent = vm.get(vm.x[4] + 20, 4)
                    modulus = vm.get(parent + 12, 4)
                assert modulus > 0
                word = 0 if repeat else (len(words) + 1) * modulus
                assert word < 2**119
                return words.setdefault(q, word)

            def offered(pc, i):
                end = vm.run(pc, (OFFER[k], RETURN), limit=1500000, reply=reply)
                assert end == OFFER[k] and vm.get(control + 16, 4) == 1 - i
                assert vm.x[7] == 0 and vm.x[26] == int(i and repeat)
                assert vm.x[17:19] == [starts[2] + 32*i, starts[3]]
                assert vm.get(frame(k, 1) + 24, 4) == i + 1
                assert vm.get(frame(k, 1) + 28, 4) == starts[2+i] + 32

            offered(SEEK[k], 0)
            vm.x[7], vm.x[26], vm.x[10] = 9, 9, 0
            offered(vm.x[1], 1)
            assert vm.get(starts[2] + 28, 4) == vm.get(starts[2] + 60, 4) == int(repeat)
            saved = vm.x.copy()
            for code, result in ((0, 0), (1, int(not repeat)), (4, 4)):
                vm.x[:] = saved
                # Scratch register values after the callback must be ignored.
                vm.x[7], vm.x[26], vm.x[10] = 9, int(not repeat), code
                assert vm.run(vm.x[1], RETURN) == RETURN
                assert (vm.x[7], vm.x[26], vm.x[10]) == (0, int(repeat), result)
                exits += 1
    print("first-pass final callback exits", exits)


def stopped_laws():
    # Two lists of two four-valued labels, matching by parity, with two outputs.
    # For each prefix reaching both cells, compare the full two-word law.
    physical = list(product(range(2), repeat=16))
    ideal = list(product(range(2), repeat=2))
    outcomes = Counter()
    for a, b, c, d in product(range(4), repeat=4):
        left, right = (a, b), (c, d)
        if a == b or c == d:
            outcomes["child duplicate"] += 1
            continue
        operands = [(left[i], right[j]) for i, j in map(pair, range(4))]
        indices = [4*x + y for x, y in operands if x % 2 == y % 2][:2]
        if len(indices) < 2:
            outcomes["supply"] += 1
            continue
        u, v = indices
        assert u != v
        observed = Counter((f[u], f[v]) for f in physical)
        for replies in ideal:
            assert observed[replies] * len(ideal) == len(physical)
        outcomes["two cells"] += 1
    assert outcomes == {"child duplicate": 112, "supply": 8, "two cells": 136}
    print("two-list prefix classes", dict(outcomes))


def power_up(x, exponent):
    # Fixed point with upward rounding after every multiplication.
    scale = 2**192

    def times(a, b):
        return (a*b + scale - 1) // scale

    assert 0 <= x <= 1 and scale % x.denominator == 0
    a, b = scale, int(x * scale)
    while exponent:
        if exponent % 2:
            a = times(a, b)
        exponent //= 2
        b = times(b, b)
    return Fraction(a, scale)


def rates():
    data = lean("Uniform2752ScreenCensus").split("def data ", 1)[1].split("def newV", 1)[0]
    rows = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([\d,\s]+)⟩", data)]
    assert len(rows) == 4 and [row[5] for row in rows] == [54398, 55563, 55713, 55304]
    screen = lean("Uniform2753ScreenRates")
    bits = [int(x) for x in re.findall(r"=> (\d+)", screen.split("def bits ", 1)[1].splitlines()[0])]
    losses = re.findall(r"=> (\d+) / 2\^(\d+) \+ 1 / 2\^(\d+)", screen.split("def loss ", 1)[1].split("def ", 1)[0])
    assert bits == [19, 23, 28, 34]
    assert losses == [("39", "36", "80"), ("1", "33", "86"), ("1", "38", "86"), ("1", "44", "86")]
    k = 2**24 // 131
    assert k == 128070
    assert "((data i).share / 10000 : ℚ) / 2 ^ bits i" in lean("Uniform2752CarryTable")
    for j, row in enumerate(rows):
        _, length, nx, _, ok, carry, _, units = row
        assert 0 < ok <= nx and k * nx * carry < 2**144
        misses = power_up(1 - Fraction(k * ok, 2**144), length)
        refusals = Fraction(nx - ok, nx)**14
        a, b, d = map(int, losses[j])
        loss = Fraction(a, 2**b) + Fraction(1, 2**d)
        share = Fraction(units, 10000 * 2**bits[j])
        margin = share - loss - misses - refusals
        assert margin > 0
        print(f"row {j}: offers {length}, margin at least {int(margin * 10**18)} / 10^18")
    return [r[1] for r in rows]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so the checks are enabled")
    lengths = rates()
    ht_shapes(lengths)
    owner_shapes(lengths)
    prefix_tests()
    offer_exits()
    stopped_laws()
