"""Price the narrow alternatives and joint cuts on the v9 RT-14c inventory."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_bodies_2752 as inventory

PACKER = "c1dd2c8baa4ad05336a7c5bb18f679ff57dfc750"
SOURCE = "802e8935756ad70416af909034c2728daa70eaa7"


def alternatives(edges, raw, bodies, source, *, combined=False, price_returns=None):
    from decl_shake import SourceLoader
    old = inventory.old

    def name(suffix):
        m, = [m for m in edges if m.endswith(suffix)]
        return m

    def reach(starts, blocked=(), replace=None):
        graph = replace or {}
        seen, todo = set(), list(starts)
        while todo:
            m = todo.pop()
            if m not in seen and m not in blocked:
                seen.add(m)
                todo.extend(graph.get(m, edges[m]))
        return seen

    def row(label, nodes):
        print(label, len(nodes), sum(raw[m] for m in nodes), sum(bodies.get(m, 0) for m in nodes))

    roots = list(old.ROOTS)
    full = reach(roots)
    light = name("JointShiftLightJoined")
    walk = name("SourceWalkGrid2752")
    grid = [name(s) for s in ("JointShiftLightTotal", "JointShiftLightTop", "JointShiftJoined",
                              "Uniform2752WalkGuardGrid")]
    assert light not in reach(grid)
    assert edges[walk][-3:] == [name("JointShiftLight"+s) for s in ("PriceThree", "FourOnce", "FiveTotal")]
    low = {light: grid, walk: edges[walk][:-3]}
    row("grid", full - reach(roots, replace={light: grid}))
    row("width", full - reach(roots, replace={walk: low[walk]}))
    lag = [name("OutsideTripleEdgePrice"), name("OutsideTripleInteriorCell")]
    total = name("OutsideTripleOwnerKeepTotal")
    window = name("SmallPinWhole")
    warm = {total, name("ChainWarmFour"), name("JointShiftDeck")}
    direct = {"LateDirectChecked"}
    rank = set(old.PROVIDERS["K"])
    pieces = {
        "low": full - reach(roots, replace=low),
        "lag-window": full - reach(roots+lag, {total, window}),
        "checked": full - reach(roots, direct),
        "narrow": full - reach(roots+[old.NARROW], rank),
    }
    blocked = {total, window} | direct | rank
    starts = roots + lag + [old.NARROW]
    union = full - reach(starts, blocked, low)
    assert union == set.union(*pieces.values())
    assert len(union) == sum(map(len, pieces.values()))
    for label, nodes in pieces.items():
        row("small-"+label, nodes)
    row("small-union", union)
    row("small-add-warm", (full - union) - reach(starts, blocked | warm, low))
    for case in ("", "L", "B", "BL"):
        omit = {m for symbol in case for m in old.PROVIDERS[symbol]}
        row("warm-after-"+(case or "none"), reach(roots, omit) - reach(roots+lag, omit | warm))

    loader = SourceLoader(source, None)
    recipes = {}
    try:
        loader.available_modules()
        for m in sorted(full):
            if m.startswith("Uniform2754LateWeightedShareR"):
                strings = re.findall(r'decRecipes "([^"]+)"', loader.read(m))
                if strings:
                    recipes[m] = sum(len(s.encode()) for s in strings)
    finally:
        loader.close()
    assert not recipes.keys() & union
    assert recipes.keys() <= bodies.keys()
    print("suffix", len(recipes), sum(recipes.values()))

    # Return Sweep and the four imports from the split, keeping Heavy blocked.
    support = [name("Uniform2752"+s) for s in ("RetainedFrontWalkFast", "RetainedFrontUnivMenuAll",
                                               "RetainedFrontMenuBridge", "FrontSplit")]
    sweep = roots + support + [name("Uniform2752SweepDonor")]
    cut = set(old.PROVIDERS["H"]) | {name("Uniform2752S1bCheckFast")}
    live = reach(sweep, cut)
    row("sweep-return", live - reach(roots+support, cut))
    packing = name("S1bRankPacking")
    assert [m for m in live if packing in edges[m]] == [name("Uniform2752SweepDirected")]
    row("sweep-concrete", live - reach(sweep, cut | {name("Uniform2752RetainedConcrete")}))
    row("sweep-packing", live - reach(sweep, cut | {packing}))
    boxes = [name("S1bBoxesK0"), name("S1bBoxesK2")]
    row("sweep-boxes", live - reach(sweep+boxes, cut | {packing}))

    if combined:
        five = set().union(*old.PROVIDERS.values())
        core = reach(roots, five)
        split = five | {name("Uniform2752S1bCheckFast")}
        no_front = reach(roots+support, split)
        no_warm = reach(roots+lag, five | warm)
        joint = reach(roots+support+lag, split | warm)
        assert joint == no_front & no_warm
        assert not (core - no_front) & (core - no_warm)
        row("all-split-warm", full - joint)
        restored = reach(sweep+lag, split | warm)
        row("all-sweep", full - restored)
        row("all-sweep-return", restored - joint)
        assert restored - joint == live - reach(roots+support, cut)
        keep = [name("Uniform2752LateDirectLow345"), name("Uniform2752LateDirectLow6"), old.NARROW]
        row("all-sweep-keeps", full - reach(sweep+lag+keep, split | warm))

        owner = {name("JointOwnerGrid22")}
        generic = [name("RadiusProofJoint"+s) for s in ("HotPaid", "Bulk", "Upper", "Tensor", "Mini", "Group")]
        alone = full - reach(roots+generic, owner)
        small = (full - union) - reach(starts+generic, blocked | owner, low)
        assert small == alone == core - reach(roots+generic, five | owner)
        assert not recipes.keys() & small
        row("owner-alone", alone)
        row("owner-small", small)
        row("owner-five", core - reach(roots+generic, five | owner))
        joint_owner = reach(roots+support+lag+generic, split | warm | owner)
        row("owner-joint", joint - joint_owner)
        row("owner-restored", joint_owner - joint)

        if price_returns is not None:
            price_returns(edges, bodies, name, reach, row, roots, full, core, no_front, no_warm,
                          joint, support, lag, split, warm, keep)

if __name__ == "__main__":
    inventory.main(PACKER, SOURCE, alternatives)
