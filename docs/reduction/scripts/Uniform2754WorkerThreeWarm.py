"""Check the released-status arithmetic in the warm note with integer operations."""

import argparse
import re
from itertools import product
from pathlib import Path


def available(i, r, marked):
    return r != 4 or i != 0 or marked


def units(s, a, r, marked):
    if s + 11 <= 36:
        return 1, 1
    if a <= 7 and not (r == 4 and marked):
        return 8, 4
    return 8, 8


def check_releases():
    changed = before = count = pins = 0
    for a, i, r, marked in product(range(9), range(4), (1, 2, 4), (False, True)):
        if not available(i, r, marked):
            continue
        count += 1
        s = 4 * a + i + 1
        old, warm = units(s, a, r, marked)
        assert 0 < warm <= old
        if old != warm:
            changed += 1
            before += a < 7
            assert (old, warm) == (8, 4)
        prepaid = 1 if marked else r
        for t in range(36, 45):
            age = t - s
            if age < 8 or (a <= 7 and r <= 2 and age < 9):
                continue
            span = 1 << age
            ceiling = (span + 2048) // 2049
            assert ceiling * 2048 <= warm * prepaid * span
            pins += 1
    assert (count, changed, before) == (207, 34, 15)
    assert pins == 1633
    print("available releases, changed, changed before word 7", count, changed, before)
    print("pin inequalities at admissible ages", pins)


def frontier_bound(last_release, radius, max_age):
    # Bound the absolute difference of two reach offsets by 2**n - 1.
    largest = 0
    for s, n in product(range(1, last_release + 1), range(9)):
        age = 36 + n - s
        if age > max_age:
            continue
        gap = (radius + 1) * (1 << age) - 1
        largest = max(largest, gap + (1 << n) - 1)
    return largest


def check_frontier():
    wide = frontier_bound(36, 4, 7)
    general = frontier_bound(36, 2, 8)
    affected = frontier_bound(32, 2, 8)
    assert (wide, general, affected) == (766, 1022, 782)
    assert max(wide, general, affected) < 1024
    print("radius 4 gap through age seven", wide)
    print(
        "radius 2 gaps through age eight for releases through 36 and 32",
        general,
        affected,
    )


def check_idle():
    # Scale both sides of each conjunct of quoted by 2048.
    failures = []
    for dark, e in product((False, True), (1, 8)):
        high = e == 8
        allowance = (4 if high else 1) if dark else 8
        first = 2048
        assert 0 <= first and 0 <= e and 0 <= 2048
        assert first <= 2048 and 256 * e <= 2048
        if e > allowance:
            failures.append((dark, e))
    assert failures == [(True, 8)]
    print("four idle fee cases, rejected (dark, endUnits)", failures)

    # Status released 6 1 1 false, with both runs dark and empty charts.
    old, warm = units(26, 6, 1, False)
    fee = 4 if old == 8 else 1
    # In 1/2048 units, the first components are 2048 on each side.
    assert 0 <= warm <= fee < old and 256 * old <= 2048
    print(
        "installed charge, revised charge, allowance in units of 1/2048", old, warm, fee
    )


# All prices below are in billionths of a micro-G.
REFERENCE = 113_464_707_401
TERMINAL = 117_578_906_000
FIRST = (5, 763, 19_844)
EXCESS = (350_957_695, 54_625_308, 976_915_953)


# Prices of the offset witnesses for loads 3 through 9, in billionths of a µG.
OFFSET = (
    147_525,
    37_353_309,
    362_714_329,
    670_876_215,
    3_953_141_624,
    380_841_687,
    929_459_554,
)
TAIL = 952_585_465_757 - 5_815_217


def check_totals():
    net = TERMINAL - REFERENCE
    assert net == 4_114_198_599
    remaining = net - sum(EXCESS)
    absolute = TERMINAL - sum(FIRST) - sum(EXCESS)
    assert remaining == 2_731_699_643
    assert absolute == 116_196_386_432 == REFERENCE - sum(FIRST) + remaining
    assert 958_920_000_000 + TERMINAL + 123_000_000 == 1_076_621_906_000
    assert sum(OFFSET) == 6_334_534_243
    direct = sum(OFFSET) + TAIL
    assert direct == 958_914_184_783 < 958_920_000_000
    assert direct + TERMINAL == 1_076_493_090_783
    print("offset direct and conditional posted allowance", direct, direct + TERMINAL)
    print("loads 6 through 28, allowed excess and absolute price", remaining, absolute)


def check_source(src):
    """Match the cited names and constants against the midpoint source layout."""

    def read(stem):
        return (src / f"Uniform2754Chain{stem}.lean").read_text(encoding="utf-8")

    def entries(text, name):
        body = text.split("def " + name + " ", 1)[1]
        values = re.search(r"\[([0-9,\s]+)\s*\]", body)
        assert values, name
        nums = tuple(map(int, values[1].split(",")))
        assert len(nums) == 28
        return nums

    complete = read("WarmProofCompleteWarm")
    assert "close afterNine now due allRemaining" in complete
    assert "afterNine : Funded 9 (936815578798/10^9)" in read("WarmProofAfterNine")
    proposal = entries(read("WarmProofWarmTail"), "proposal")
    assert proposal[:9] == (0,) * 9 and sum(proposal) == TAIL
    stems = ("Q3", "FourPrice") + ("WarmTail",) * 5
    for i, (name, value) in enumerate(zip(stems, OFFSET, strict=True), start=2):
        test = f"Tight.Witness (2^500) {i} ({value}/10^9)"
        assert test in read("WarmProof" + name), (name, i)
    assert "sharedInvoice now hu (covers hu keep) due" in read("WarmProofQ3")
    for q in range(10, 29):
        statement = f"load{q} : Tight.Witness (2^500) {q-1} ({proposal[q-1]}/10^9)"
        assert statement in read(f"WarmProofTraceLagHornerAnyQ{q}Load"), q
        assert f"exact L{q}.load{q}" in complete, q

    prefix = "RadiusProofJointShift"
    reference = entries(read(prefix + "Forecast"), "fiveReference")
    assert reference[:5] == (0, 0, *FIRST) and sum(reference) == REFERENCE
    for i, stem in enumerate(("PriceThree", "FourOnce", "FiveTotal"), start=2):
        price = f"joined {i} ≤ fiveReference {i} + {EXCESS[i-2]}/10^9"
        assert price in read(prefix + "Light" + stem), i
    assert "warm := 958920/1000" in read("PhysicalInvoiceBatched")
    assert "117578906/10^6" in read("PhysicalInvoiceBudget")
    print("matched the 26 warm witness prices and the terminal constants")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, help="src directory at fdc99f47")
    args = parser.parse_args()
    check_releases()
    check_frontier()
    check_idle()
    check_totals()
    if args.source_dir is not None:
        check_source(args.source_dir)
