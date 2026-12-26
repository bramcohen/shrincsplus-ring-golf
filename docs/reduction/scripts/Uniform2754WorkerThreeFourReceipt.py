"""Check the direct witnesses, signed deltas and natural-deck sum for the four layers."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeWalkSum import check_logs, read_prices
from Uniform2754WorkerThreeWarm import check_frontier, check_releases

MAIN = "83e7a517acff156c436bdad75bdaef77724641b4"
FIX = "1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0"
CHAIN = "Uniform2754Chain"
SHIFT = CHAIN + "RadiusProofJointShift"
RIM = CHAIN + "Rim"
RATE = "Uniform2754OrdinaryHistoryDrawPrecise"


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args], text=True)


def source(tag, module):
    return git("show", f"{tag}:src/{module}.lean")


def check_sources():
    # Compare named source files, including the objects used to join the two prices.
    # This is not a transitive dependency comparison or a Lean build.
    common = [
        *("Alias29" + x for x in ("ContactsPartition", "ContactsOccurrence", "ContactsBill",
                                  "ContactsWaveCases", "Balance", "Normalize")),
        *("Uniform2754" + x for x in ("FinalOccurrence21", "FinalLoads21", "OutsideTripleEdgePrice",
                                     "OrdinaryHistoryProbePickGuide", "OrdinaryHistoryProbePickBandsFinal")),
        *(CHAIN + x for x in ("PhysicalInvoiceSplit", "PhysicalInvoiceBudget", "WarmProofRows",
                              "WarmProofInvoice", "WarmProofQ3", "WarmProofTraceReady")),
        *(RIM + x for x in ("WarmLibrary", "WarmCore", "WarmShared", "WarmIdle", "WarmBridge",
                            "WarmSweep", "WarmMasks", "Quote")),
        *(SHIFT + x for x in ("Deck", "Joined", "LightJoined", "Forecast", "LightPriceThree",
                              "LightFourOnce", "LightFiveTotal")),
    ]
    paths = [f"src/{name}.lean" for name in common]
    assert len(set(paths)) == len(paths)
    left, right = (git("ls-tree", "-r", tag, "--", *paths) for tag in (MAIN, FIX))
    assert left == right and len(left.splitlines()) == len(paths)
    bridge = (CHAIN + "BandsPosted", "Uniform2752ChainWarmFour", "Uniform2752Receipt")
    imports = set()
    for module in bridge:
        deps = re.findall(r"^import (\w+)$", source(MAIN, module), re.MULTILINE)
        assert deps and set(deps) <= set(common) | set(bridge)
        imports.update(deps)
    assert imports & set(bridge) == {CHAIN + "BandsPosted"}
    assert "| none,none => basicWeight v 1" in source(MAIN, RATE)
    changed = source(FIX, RATE)
    assert "| none,none => Warm.basicWeight v 1" in changed
    assert "exact Warm.basic hu hw (smaller next sub)" in changed
    assert "selected : Current := fun _ _ _ => rfl" in source(FIX, RIM + "WarmSelected")
    assert "theorem four_total_of_delta_at " in source(MAIN, "Uniform2752ChainWarmFour")
    assert "10^6 * tableCost (posted (netComputed guide) 26) ≤ F" in source(MAIN, "Uniform2752Receipt")
    print("identical named files", len(paths), "no-ticket rule differs")
    print("common direct imports of bridge", len(imports - set(bridge)))


def direct_prices():
    modules = ["Q3", "FourPrice", "FiveTightPrice", "SixPrice", "SevenPackedPrice",
               "TraceLagHornerMenuQ8Load", *(f"TraceLagHornerAnyQ{q}Load" for q in range(9, 29))]
    names = ["Three", "Four", "FiveTight", "Six", "Seven", "Eight", *map(str, range(9, 29))]
    prices = [0, 0]
    for q, (module, name) in enumerate(zip(modules, names, strict=True), 3):
        data = source(FIX, CHAIN + "WarmProof" + module)
        declaration = rf"^theorem load{name}\s*:\s*Tight\.Witness \(2\^500\) {q - 1} \((\d+)/10\^9\) :="
        amount, = re.findall(declaration, data, re.MULTILINE)
        prices.append(int(amount))
    tail = source(FIX, CHAIN + "WarmProofWarmTail").split("def proposal ", 1)[1]
    proposal = list(map(int, re.search(r"\[([\d,\s]+)\]", tail)[1].split(",")))
    assert proposal == [0] * 9 + prices[9:]
    q3 = source(FIX, CHAIN + "WarmProofQ3")
    caps = re.search(r"\[([\d,\s]+)\]", q3.split("def groupedCaps ", 1)[1])[1]
    reference = tuple(map(int, caps.split(",")))
    assert len(prices) == len(reference) == 28
    delta = [p - r for p, r in zip(prices, reference, strict=True)]
    assert delta[:3] == [0, 0, 0]
    assert sum(reference) == 931_674_851_055 and sum(delta) == 27_239_333_728
    assert sum(prices) == 958_914_184_783
    print("direct", sum(prices), "reference", sum(reference), "signed delta", sum(delta))
    return prices, delta


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for the receipt check")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="print q, direct, delta and terminal ceilings")
    parser.add_argument("logs", nargs="*", type=Path, help="Walk and HighWalk output covering loads 3 to 28")
    args = parser.parse_args()
    check_sources()
    check_releases()
    check_frontier()
    amounts, delta = direct_prices()
    forecast = SHIFT + "Forecast"
    assert (ROOT / "src" / f"{forecast}.lean").read_text(encoding="utf-8") == source(MAIN, forecast)
    widths, reference = read_prices()
    if args.logs:
        check_logs(args.logs, widths)
    terminal = [0, 0] + [sum(widths[q]) for q in range(3, 29)]
    coarse = terminal.copy()
    for i, stem in enumerate(("PriceThree", "FourOnce", "FiveTotal"), start=2):
        theorem = source(MAIN, SHIFT + "Light" + stem)
        excess, = re.findall(rf"theorem paidJoined\w+ : joined {i} ≤ fiveReference {i} \+ (\d+)/10\^9", theorem)
        coarse[i] = reference[i] + int(excess)
    # Reconcile the replacement at exactly loads 3 to 5 inside the first band.
    assert terminal[2:9] == [20, 630, 16156, 191612, 1393237, 7129420, 27877496]
    assert sum(terminal[2:5]) == 16_806
    assert sum(terminal[5:9]) == 36_591_765
    assert sum(terminal[2:9]) == 36_608_571
    assert coarse[2:5] == [350_957_700, 54_626_071, 976_935_797]
    assert sum(coarse[2:5]) == 1_382_519_568
    assert coarse[:2] == terminal[:2] and coarse[5:] == terminal[5:]
    if args.rows:
        print("q P delta Walk with_paid_3_to_5")
        for i in range(28):
            print(i + 1, amounts[i], delta[i], terminal[i], coarse[i])
    batched = source(MAIN, CHAIN + "PhysicalInvoiceBatched")
    targets = source(MAIN, CHAIN + "PhysicalInvoiceBudget").split("def targets ", 1)[1]
    old = int(re.search(r"warm := (\d+)/1000", batched)[1]) * 10**6
    old += int(re.search(r",(\d+)/10\^6⟩", targets)[1]) * 1000
    assert old == 1_069_202_906_000
    for rows, expected in ((terminal, 103_713_903_664), (coarse, 105_096_406_426)):
        assert sum(rows) == expected
        posted = sum(amounts) + sum(rows)
        assert posted < old
        print("terminal", sum(rows), "F", posted, "retained", posted + 123_000_000, "room", old - posted)


if __name__ == "__main__":
    main()
