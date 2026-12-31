"""Check the two bills against their sources, with optional full row replays.

The short run reads the published ceilings and reconstructs the one
Early row used in the rounding argument. See the same-stem note for
all 51 Early rows and the 9,704 affine cases. Python 3.11 or later.
"""

import argparse
import re
import sys
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, comb, floor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import LargeSums2752 as large
import Uniform2754WorkerThreeInteriorCheap as cheap
import Uniform2754WorkerThreeWalkSum as walk

T = 2**20
WIDTHS = (16, 32, 64)
EARLY = large.full.early
NOTE = HERE.parent / (Path(__file__).stem + ".md")


def ceilings():
    """Each q occurs in exactly one of the two tables."""
    table = NOTE.read_text().split("## Pair ceilings for the replay", 1)[1]
    result = {}
    for q, *values in re.findall(r"^\| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", table, re.M):
        for u, t in zip(WIDTHS, values, strict=True):
            pair = u, int(q)
            assert pair not in result and int(t) > 0
            result[pair] = int(t)
    assert result.keys() == {(u, q) for u in WIDTHS for q in range(4, 46)}
    return result


def spill(u, q):
    return sum(Q(m * comb(q, n), base**n) for m, n, base in
               [(1, 34, u), (1, 19, 16*u), (10, 13, 2048), (11, 15, 1024)])


def high_rows(w, table, full):
    """Use the original capped First rows at BOTH early and middle dates."""
    low = {p: v for p, v in w.items() if p[1] < 46}
    assert len(low) == 51 and len(w) - len(low) == 78
    assert all(spill(*p) == EARLY.blocks.spill(*p) for p in low)
    paid = sum(v * spill(*p) for p, v in low.items())
    assert Q("303596.06") < paid < Q("303596.07")

    caps = large.limits("Uniform2752HeavyBillParts")
    assert caps == large.limits("Uniform2752SecurityInputsBands")
    sweep, middle, last = caps[:3], caps[4], caps[5]
    assert sum(sweep) == 5_284_316
    # Use the original totals. No change of exit brackets or middle spill.
    ranges = large.rows("DeepSweep", r"^\| (16|32|64) \| 46…(\d+) \| (\d+) \|$")
    assert [tuple(map(int, row)) for row in ranges] == [
        (u, max(n for v, n in w if v == u), bound)
        for u, bound in zip(WIDTHS, sweep, strict=True)
    ]
    old, mid = map(int, large.rows("Uniform2754WorkerThreeLarge",
                                  r"^\| 29…45 \| (?:0…25|26…35) \| [^|]+ \| (\d+) \|$"))
    assert old - caps[3] == 303_597 and mid == middle
    final = [tuple(map(int, row)) for row in large.rows(
        "DeepFinal", r"^\| (3[6-9]|4[0-3]) \| (\d+) \| (\d+) \|$")]
    assert [j for j, _, _ in final] == list(range(36, 44))
    assert sum(g for _, g, _ in final) == 114_961_731
    assert sum(m for _, _, m in final) == 205 and last == 114_961_731 + 205

    # Take the spill out of the COMPUTED expression before rounding.
    original = 0
    digest = sha256()
    if full:
        EARLY.check_sites()
    for q, u in sorted((q, u) for u, q in low):
        if not full and (u, q) != (32, 30):
            continue
        p = EARLY.low(u, q, False)
        s = spill(u, q)
        assert 0 < s < p <= 1
        x = w[u, q] * p
        original += ceil(x)
        row = ceil(w[u, q] * (p - s))
        assert row == table[u, q], (u, q, row)
        digest.update(f"{u} {q} {row}\n".encode("ascii"))
        if (u, q) == (32, 30):
            assert Q("34802452.01589") < x < Q("34802452.01590")
            assert old - paid - (ceil(x) - x) < Q("390189041.96") < caps[3]
    if full:
        assert original == old
        assert digest.hexdigest() == "f25c6e2143cd330fe28a0654d9c758b288af210f8bdf015e32fd0c6ee30920bd"
        print("Recomputed all 51 Early rows", digest.hexdigest())

    totals = [sum(table[u, q] for q in range(29, 46)) for u in WIDTHS]
    assert totals == [211_593_116, 176_913_721, 1_682_203]
    assert sum(totals) == caps[3] - 2
    deep = sum(sweep) + old + middle + last
    limit = (Q("713.58") - 109 * Q(4002, 4379)) * T
    assert deep == 520_025_277 < floor(limit) == 643_788_026
    print("Capped Early", sum(totals), "room", caps[3] - sum(totals), "large_note", deep)


def weights():
    """Continue the large weights downwards with the very same pooled row."""
    high = large.weights()
    small = EARLY.weights({(k, q) for k in range(3) for q in range(1, 29)})
    both = high | small
    assert len(both) == len(high) + len(small) == 213
    for k, u in enumerate(WIDTHS):
        row = re.search(rf"if k = {k} then \[([\d, ]+)\]", large.source("Alias29Pooled"))[1]
        pool = list(map(int, row.split(",")))
        end = (69, 73, 74)[k]
        assert {q for v, q in both if v == u} == set(range(1, end))
        for q in range(1, end):
            assert both[u, q] == high[u, 29] * Q(pool[q], pool[29]) > 0
    inner = {p: v for p, v in small.items() if p[1] >= 4}
    assert len(inner) == 75 and inner == cheap.F.J.weights()
    print("Common weights", len(both), "low", len(small), "high", len(high))
    return inner, high


def old_tables(w):
    src = large.source("Uniform2752InteriorBandTicks")
    body = src.split("def tickSum ", 1)[1].split("def numerator ", 1)[0]
    rows = re.findall(r"\| ([012]), (\d+) => (0x[\da-f]+|\d+)", body)
    old = {(16 << int(k), int(q)): int(t, 0) for k, q, t in rows}
    assert len(rows) == len(old) == 75 and old.keys() == w.keys()
    src = large.source("Uniform2752InteriorFoldSpill").split("def spillTab ", 1)[1]
    raw = re.findall(r"\[([\d, ]+)\]", src.split("def spillTicks ", 1)[0])
    sp = {(u, q): int(n) for u, ns in zip(WIDTHS, raw, strict=True)
          for q, n in enumerate(ns.split(","), 4)}
    assert sp == {p: ceil(v * spill(*p)) for p, v in w.items()}
    assert sum(sp.values()) == 3_752_528
    assert sum(old.values()) + sum(sp.values()) == 2_530_580_843
    return old, sum(sp.values())


def affine_rows(directory, shard, w, old, table):
    """Match by group AND endpoint, independently of part and audit order."""
    bands = cheap.selected()
    assert len(bands) == 9704
    parts = [(directory / "affine" / f"part{i}").read_bytes() for i in range(4)]
    cheap.verify_parts("affine", parts, None)
    values = {}
    new_ticks, old_ticks = Counter(), Counter()
    pooled = Counter()
    zeros = set()
    for part, data in enumerate(parts):
        for line in data.splitlines():
            group, e, y, t = map(int, line.split())
            b = bands[group, e]
            assert group % 4 == part and (group, e) not in values
            assert 0 <= y <= b.x and b.price(y) == t
            if b.x == 0:
                zeros.add((b.u, b.q, b.j, b.triple, b.previous, e))
            values[group, e] = y
            pooled[b.u, b.q] += y
            new_ticks[b.u, b.q] += t
            old_ticks[b.u, b.q] += b.ticks
    assert values.keys() == bands.keys()
    assert zeros == {(u, 4, j, False, 0, 4) for k, u in enumerate(WIDTHS)
                     for j in range(1, 5-k)}
    assert old_ticks == old and sum(new_ticks.values()) == 2_220_773_147
    worst, key = max((Q(values[i], b.x), i) for i, b in bands.items() if b.x)
    assert key == (1988, 4) and worst < Q(941_740, 10**6)
    for (u, q), weight in w.items():
        d = u**q * 2**200
        assert ceil(weight * pooled[u, q] / d) == table[u, q] <= new_ticks[u, q]
    print("Affine comparisons", len(values), "zeros", len(zeros), "worst", *key)
    if shard is not None:
        # Use the independent scalar advance on unshifted children.
        from Uniform2754WorkerThreeInteriorCheapCheck import scalar
        digest = sha256()
        count = 0
        for (i, e), b in bands.items():
            if cheap.T.frozen.LOADS.index(b.q) % 4 != shard:
                continue
            f = b.compute(cheap.PROFILES["affine"], step=scalar)
            y = values[i, e]
            assert 0 <= f <= y <= b.x
            digest.update(f"{i} {e} {f} {y}\n".encode("ascii"))
            count += 1
        assert count == (2633, 2372, 2347, 2352)[shard]
        print("Scalar shard", shard, "cases", count, "digest", digest.hexdigest())


def interior(w, table, directory, shard, thresholds):
    old, sp = old_tables(w)
    rows = {p: table[p] for p in w}
    assert min((old[p] - rows[p], p) for p in w) == (31, (32, 4))
    assert sum(rows.values()) == 2_220_768_243
    assert cheap.PROFILES["affine"].ticks == sum(rows.values()) + sp + 4904
    if directory is not None:
        affine_rows(directory, shard, w, old, table)
    if thresholds:
        for u, q in sorted(w):
            d = u**q * 2**200
            print("Threshold", u, q, *(floor(d * b[u, q] / w[u, q]) for b in (old, rows)))
    print("Interior pairs", len(rows), "old", sum(old.values()) + sp,
          "pooled affine", sum(rows.values()) + sp, "saved", 4904)
    return sum(old.values()) + sp, sum(rows.values()) + sp


def expect(module, *fragments):
    """Textual change detectors for the relevant Lean interfaces."""
    s = re.sub(r"\s+", "", large.source(module))
    for fragment in fragments:
        assert re.sub(r"\s+", "", fragment) in s, (module, fragment)


def source_checks():
    expect("Alias29Normalize", "npos t * common t (j.val+1)")
    expect("Alias29ContactsPartition",
           "avg (fun a : Bucket n => Load.unitCap k * avg (fun r : Ticket => Masks.ind (p k n a r)))")
    expect("Alias29Balance", "tableCost repairRate = smallBill pairedRate + smallBill deepRate",
           "largeBill coreHeavy = largeBill (during bothRate) + largeBill (during deepRate)")
    expect("Uniform2752LargeCut", "28 < i + 1 ∧ i + 1 < edgeCut k",
           "(npos k : ℚ) * Load.common k q * Load.unitCap k")
    expect("Uniform2752InteriorFoldRows", "2^20 * 10^6 * weightW k q",
           "interiorD k (i.val+1) a r ∧ A k (i.val+1) a r) ≤ cs k (i.val+1)")
    expect("Uniform2754ChainPhysicalInvoiceSplit",
           "totalCost exactRows = totalCost tripleRows + totalCost otherRows + totalCost gapRows")
    expect("Uniform2754ChainRimPostLagLoad", "if inRange j ∧ 4 ≤ i.val+1 then X j k i else 0")
    expect("Uniform2754OrdinaryHistorySplitThree", "1 ≤ j.val ∧ j.val ≤ 27")
    expect("Uniform2754FinalLoads21", "∑ d : Fin 4, occurrenceCost (deepAt (28+d.val)) k (i.val+3)")
    expect("Uniform2754OutsideTripleEdgePrice", "if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val))")
    expect("Uniform2752InteriorFoldHelpers",
           "(site k r t + 1024 + (Event.turn r t).toNat) % 2049",
           "site k x t = arrivalSite k r t ∧ Event.turn x t = !Event.turn r t",
           "site k x 0 = site k r 0", "site k x 4 = site k r 4",
           "site k x (8 + 4*b.val) = site k r (8 + 4*b.val)",
           "(range 4).biUnion fun i => univ.filter fun x => ArrivesAt k r x (4*b.val + i)",
           *(f"theorem {h} (k : Fin 3) (n : ℕ)" for h in ("h₁", "h₂", "h₃", "h₄", "cover")))
    helpers = large.source("Uniform2752InteriorFoldHelpers").split("def A ", 1)[1]
    cover = large.source("Uniform2752HeavyBillParts").split("(cover :", 1)[1]
    left = helpers.split("¬ (", 1)[1].split("\ntheorem cover", 1)[0].strip()
    right = cover.split("¬ A k n a r →", 1)[1].split("(rest :", 1)[0].strip()
    assert left.split() == right.split()
    expect("Uniform2752SpillWire", "≤ 303597 + s")
    expect("Uniform2752HeavyBillParts", "10^6 * largeBill (during bothRate) ≤ 109 * 4002 / 4379")
    expect("Uniform2752M1", "charge S (smallBill pairedRate) ≤ 5713/4379 * (2786815191/10^6)")
    expect("Uniform2752LocalFourHM1Fold", "balance : F + J + L ≤ 47115/10")
    expect("Uniform2752SecurityInputsBands", "F ≤ 106402/100", "J ≤ 25033/10", "L ≤ 1144")
    expect("Uniform2752SecurityInputsFold", "F ≤ 1432", "J ≤ 4271/2", "L ≤ 1144")
    expect("Uniform2752FinalPProductRootCostV5N",
           "10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375",
           "10^6 * largeBill coreHeavy ≤ 71358/100",
           "380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q")


def retained():
    z = "(fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d)"
    expect("Uniform2752LocalFourJoint", "theorem fourCheck_joint", "jointValid1 W ready")
    expect("Uniform2752LocalFourNatural",
           "posted (localFour guide) 26", "fourCheck_joint sharedRaw.expand sharedReady",
           "localFour26 guide (four_total_at_four hu direct terminal)")
    expect("Uniform2752LocalFourM1", "directPrice unit " + z + " ≤ D",
           "dutyPrice (Radius.naturalDeck gridUnit) ≤ T", "≤ D + T + 123/1000",
           "actualFour_total hu direct terminal", "rw [retained_exact] at h")
    expect("WarmDirect2752", "directPrice (2^500) " + z + " ≤ 958914184783 / 10^9")
    caps = large.source("WarmDirect2752").split("def ceilings", 1)[1]
    warm = list(map(int, re.search(r"\[([\d,\s]+)\]", caps)[1].split(",")))
    assert len(warm) == 28 and sum(warm) == 958_914_184_783
    [(direct, delta, installed)] = large.rows(
        "RetainDelta2752", r"^\| 3–28 \| ([\d.]+) \| ([\d.]+) \| ([\d.]+) \|$")
    assert (direct, delta, installed) == ("918.182972", "154.315223", "1072.498194")

    prefix = "Uniform2754ChainRadiusProofJointShift"
    expect(prefix + "Joined", "dutyPrice (naturalDeck gridUnit) ≤ ∑ i,measured i")
    expect(prefix + "LightJoined", "measured t ≤ joined t", "| _ => measured t")
    joined = large.source(prefix + "LightJoined").split("def joined ", 1)[1].split("theorem", 1)[0]
    assert list(map(int, re.findall(r"\| (\d+) =>", joined))) == list(range(2, 19))
    prices, _ = walk.read_prices()
    small = []
    for i, name in enumerate(("PriceThree", "FourOnce", "FiveTotal"), 2):
        text = large.source(prefix + "Light" + name)
        small.append(int(re.search(rf"measured {i} ≤ (\d+)/10\^9", text)[1]))
    full = sum(map(sum, prices.values()))
    short = sum(small) + sum(sum(prices[q]) for q in range(6, 29))
    assert (full, short) == (103_713_903_664, 105_096_406_426)
    terminals = Q(full, 10**9), Q(short, 10**9)
    f = [d + t for d in (Q(direct), Q(sum(warm), 10**9)) for t in terminals]
    assert f == list(map(Q, ("1021.896875664", "1023.279378426", "1062.628088447", "1064.010591209")))
    assert max(f) < Q("1064.02") < Q(installed) + terminals[1] < 1432
    return f


def balances(old, pooled):
    expect("LateDirectChecked", "pooled direct ≤ 723609753")
    expect("Uniform2754ChainLateProofDpWeightedClose", "D + 89609654 + I ≤ batchedLateTicks")
    expect("Uniform2754ChainLateProofDpIncompleteClosed", "pooled incomplete ≤ 384789314")
    expect("Uniform2754ChainPhysicalInvoiceBatched", "def batchedLateTicks : ℕ := 1199570944")
    late = 723_609_753 + 89_609_654 + 384_789_314
    assert 1_199_570_944 - late == 1_562_223 and Q(1_199_570_944, T) <= 1144
    f = retained()
    ceiling = Q("4711.5")
    assert Q(old, T) <= Q("2413.35") <= Q("2503.3")
    assert Q("1064.02") + Q("2503.3") + 1144 <= ceiling
    assert Q(pooled, T) <= Q(4271, 2) and 1432 + Q(4271, 2) + 1144 == ceiling
    assert floor(T * (ceiling - f[1] - 1144)) - old == 137_227_839
    assert floor(T * (ceiling - f[3] - 1144)) - old == 94_518_067
    ell = ceiling + Q(123, 1000) + Q(9199, 1000)
    m1 = Q(5713, 4379) * Q(2_786_815_191, 10**6) + Q(5713, 4002) * ell
    assert m1 == Q(108096324908263, 10419000000) < 10375
    print("Conditional balances", len(f), "late ticks", late, "M1 at cap", m1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--early", action="store_true", help="recompute all 51 Early rows")
    parser.add_argument("--affine", type=Path, help="generator directory containing affine/part0 to part3")
    parser.add_argument("--scalar", type=int, choices=range(4), help="also check this shard at full precision")
    parser.add_argument("--thresholds", action="store_true", help="print u q original-limit pooled-limit")
    args = parser.parse_args()
    if args.scalar is not None and args.affine is None:
        parser.error("--scalar needs --affine")
    source_checks()
    table = ceilings()
    w, high = weights()
    old, pooled = interior(w, table, args.affine, args.scalar, args.thresholds)
    balances(old, pooled)
    high_rows(high, table, args.early)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
