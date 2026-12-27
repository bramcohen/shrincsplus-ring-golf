"""Check the numbers and small finite witnesses in MaskCosts. Python 3.11+."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import re
import subprocess

PIN = "1ee59c3774fe8a3ea57cfd8ec0505f49a867f544"
AVG = "a1341891cf472b8a9d489fd0acdd9a80a0962cf5"
HERE = Path(__file__).resolve().parent


def lean(module, pin=PIN):
    return subprocess.check_output(
        ["git", "-C", HERE, "show", f"{pin}:src/{module}.lean"], text=True
    )


def tops():
    text = lean("Uniform2752FinalPTopsMask")
    installed = lean("Uniform2752FinalPTopsAvg", AVG)
    # Compare everything from the first options through the end, including
    # variable binders, proof applications and the seven axiom reports.
    ns = "_root_.Uniform2752.Reuse.Mask."
    raw = "_root_.Alias29.U2754.Images.RawTable"
    start = "set_option autoImplicit false"
    expected = text.split(start, 1)[1]
    for old, new in [
        ("_mask", "_avg"),
        ("Wm : ShrincsGolf", f"Wm : {raw} → ShrincsGolf"),
        (ns+"Bounds", ns+"NuBounds"),
        ("(Experiment.Seed Dm)", f"({raw} × Experiment.Seed Dm)"),
        (ns+"mask Lm Wm", ns+"productFail Lm Wm"),
        ("(Experiment.original Dm)", f"({ns}avgKeys {ns}nu (Experiment.original Dm))"),
        ("law_avg", "law_installed"),
    ]:
        assert old in expected
        expected = expected.replace(old, new)
    assert expected == installed.split(start, 1)[1]
    fields = {}
    for theorem in text.split("\ntheorem ")[1:]:
        name = theorem.split()[0].removeprefix("witnessed_point2752_36c").removesuffix("_mask")
        assert name not in fields
        signature = theorem.split(" := by", 1)[0]
        assert "Uniform2752.Reuse.Mask.mask Lm Wm" in signature
        flags = (" : Comparison ", "(weak :", "(env :", "(debit :", "(short :", "(data :")
        fields[name] = tuple(i for i, flag in enumerate(flags) if flag in signature)
        if "(weak :" in signature:
            assert "weakBill point2752 h (Q-2) w t n" in signature
            assert "2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41" in signature
        if "(env :" in signature:
            assert "EnvironmentP (ξ k) point2752 (p k)" in signature
    assert fields == {
        "underAverage": (0,),
        "Cells": (1, 4, 5),
        "Comparison": (0, 1, 4),
        "ComparisonTrue": (0, 1, 4),
        "Records": (1, 2, 3, 4),
        "RecordsB": (1, 2, 3, 4),
        "RecordsGap": (2,),
    }
    assert "witnessed_point2752_36cStoreUA" in lean("Uniform2752FinalPTopPoint36RecordsGap")
    print("fixed and installed mask statement pairs", len(fields))


def masses():
    point = lean("Uniform2752FinalPPoint2752")
    old = lean("Uniform2754DrawDigest")
    assert "⟨197, by decide, 75723, by decide⟩" in point
    assert "4379*98791" in old
    assert 29*151 == 4379 and 4379*98791 == 432605789
    assert 29*197 == 5713 and 5713*75723 == 432605499
    assert 2**62 // 255**6 == 16773
    base = Fraction(2**81 * 39 * 135 * 255**15 * 16773, 2**256)
    assert 5 < 380688 * 5713 * base < 6
    assert (2**59 + 131) * 2**127 <= 131 * 2**179
    assert Fraction(2**59 + 131, 131 * 2**179) > Fraction(1, 2**128)

    keys = lean("MomentKeyMass")
    limits = []
    for guard in ("strong", "usable"):
        body = keys.split(f"def {guard} ", 1)[1].split("def ", 1)[0]
        bounds = tuple(map(int, re.findall(r"\.card ≤ (\d+)", body)))
        limits.append(bounds)
    assert limits == [(614407, 82, 2, 0), (614407, 145, 12, 5)]
    z = 2**18 * (5*960 + 6*32) * (5*312 + 6*100)
    assert z == 2826625351680

    def minimum(a, b, c, d):
        return z - 36*(a + 512*b) - 512*4992*6*(c + 512*d)

    strong, usable = (minimum(*t) for t in limits)
    assert (strong, usable) == (2826571050756, 2787157849860)
    assert 5713 * usable - 4379 * z == 3545240381243460
    assert base * 5713 * usable / z >= Fraction(1, 120000)
    assert (z - minimum(614407, 145, 12, 0)) * 8192 <= usable
    print("old upper, new lower (multiples of base / Z)", 4379*z, 5713*usable)

    # Joint bounds at the first excluded cardinality. Compute the ratios
    # directly, without using the values of the Lean tail theorems.
    sizes = [512*992*512*412, 992*512*412, 512*412, 412]
    bits = [19, 23, 28, 34]
    orders = [(110, 58, 3, 1), (110, 121, 13, 6)]
    labels = ["leaf", "branch", "suffix", "top"]
    joint = re.findall(r"^  h(\d+) : Joint keys \(fun x => \(a x\)\.(\w+)\) \(2\^(\d+)-1\) (\d+)$",
                       keys, flags=re.MULTILINE)
    assert [(int(i), label, int(b), int(k)) for i, label, b, k in joint] == [
        (j, labels[j], bits[j], orders[0][j]) for j in range(4)
    ] + [(j+3, labels[j], bits[j], orders[1][j]) for j in range(1, 4)]
    refined = lean("Alias29ExternalRefined")
    denominators = list(map(int, re.findall(r"≤ reciprocal (\d+)", refined)))
    assert len(denominators) == 4
    for i, (bounds, ks) in enumerate(zip(limits, orders, strict=True)):
        upper = Fraction()
        for j, (n, k, b, u) in enumerate(zip(sizes, ks, bits, bounds, strict=True)):
            tail = Fraction(comb(n, k), comb(u+1, k) * (2**b-1)**k)
            if i == 0:
                assert tail <= Fraction(1, denominators[j])
            upper += tail
        assert upper <= Fraction(1, 2**(24 if i == 0 else 160))
    bound = sum(Fraction(1, d) for d in denominators)
    assert bound == Fraction(re.search(r"def massBound : ℚ := (\d+/\d+)", refined)[1])
    assert bound < Fraction(2407, 10**11)
    assert Fraction(1, 2**128) <= Fraction(2, 2**127)
    assert 2**41 * Fraction(1, 2**272) == Fraction(1, 2**231)
    print("joint tails checked", len(joint), "refined upper < 2407 / 10^11")


def witnesses():
    # The same row majorant B applies to both coins. Vary their quote,
    # retry probability, exponent and law, including a zero-mass coin.
    choices = tuple(product(range(3), range(3), range(3)))
    cases = 0
    for x, y in product(choices, repeat=2):
        terms = [(v, 1 - Fraction(p, 2)**n) for v, p, n in (x, y)]
        for weight in range(5):
            support = [(w, price, extra)
                       for w, (price, extra) in zip((weight, 4-weight), terms) if w]
            rare = sum(w*(price + extra) for w, price, extra in support) / 4
            weak = 2 + max(extra for _, _, extra in support)
            assert rare <= weak
            assert sum(w*price for w, price, _ in support) <= 4*max(p for _, p, _ in support)
            cases += 1
    rows = ((0, 2), (2, 0))
    assert sum(map(min, rows)) == 0 < min(map(sum, zip(*rows))) == 2
    print("common-row coin laws", cases)


def environment():
    # One message coordinate, three raw words. Two decode to none and
    # one to present. The unused entry can affect a proposed kept flag.
    reps = defaultdict(list)
    for i, present in product(range(2), range(2)):
        word = 2 if present else i
        mass = Fraction(1 if present else 2, 6)
        reps[word].append((2*i + present, mass))
    assert set(reps) == set(range(3))
    assert all(sum(p for _, p in pre) == Fraction(1, 3) for pre in reps.values())
    strict = 0
    for wins in product(range(2), repeat=4):
        lower = tuple(min(wins[j] for j, _ in reps[y]) for y in range(3))
        mean = sum(p*wins[j] for pre in reps.values() for j, p in pre)
        assert Fraction(sum(lower), 3) <= mean
        strict += Fraction(sum(lower), 3) < mean
        # Maximize an admissible g on the grid 0, 1/2, 1 for each word.
        opt = max(sum(g) for g in product(range(3), repeat=3)
                  if all(g[y] <= 2*wins[j] for y, pre in reps.items() for j, _ in pre))
        assert opt == 2*sum(lower)
    assert strict == 8
    for loss, premium, moved in product(range(2), repeat=3):
        fee = 1 if loss + premium else moved
        residual = (1-loss)*(1-premium)*moved
        assert fee == int(loss or premium) + residual
        assert fee - loss - premium == residual - loss*premium
    print("reward tables", 16, "strict minima", strict, "fee cases", 8)


def mixture():
    # A layout with a singleton fibre and a layout with three raw tables.
    # Uniformly choosing a layout and then a member has full support.
    layouts = (0, 1, 1, 1)
    nu = [Fraction(1, len(set(layouts))*layouts.count(u)) for u in layouts]
    assert sum(nu) == 1 and min(nu) > 0 and nu[0] != nu[1]
    for event in product(range(2), repeat=len(layouts)):
        by_layout = sum(Fraction(sum(x for v, x in zip(layouts, event) if v == u),
                                 layouts.count(u)) for u in set(layouts)) / len(set(layouts))
        assert by_layout == sum(w*x for w, x in zip(nu, event))
    print("installed-table events", 2**len(layouts))

    # A two-valued exterior, a fresh bit and a masked event per exterior.
    # Check every 0/1 reward and the difference between an integrated
    # positive part and taking positive parts first.
    weights = (Fraction(1, 3), Fraction(2, 3))
    cases = 0
    for mask in product(range(2), repeat=2):
        for reward in product(range(2), repeat=4):
            def kept(e, r):
                return mask[e] * reward[2*e+r]

            initial = sum(weights[e] * kept(e, r) / 2 for e, r in product(range(2), repeat=2))
            fresh = sum(weights[e] * kept(e, s) / 4 for e, _, s in product(range(2), repeat=3))
            assert initial == fresh
            cases += 1
    assert max(sum(w*x for w, x in zip(weights, (2, -1))), 0) == 0
    assert sum(w*max(x, 0) for w, x in zip(weights, (2, -1))) > 0
    print("fresh-coordinate means", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so the checks are enabled")
    tops()
    masses()
    witnesses()
    environment()
    mixture()
