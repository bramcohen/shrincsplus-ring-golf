"""Reprice signer and joint cuts on the assembled v11 and shifted Reader graphs."""
from collections import deque
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent))
import size_provider_bodies_2752 as inventory

BASE = "084990a9ed812b6746b4a7ac81d6e46c04488efd"
CERT = "f4be0e7c7d188f72d4ea3e762abd622598564c67"
TREE = "335ea9efaef1bdf19f83e88c40dead3fb09b5ec8"
PACKER = "d15ad81a7a489fc228010b4df17b6402d8bdc5db"

# Use the #623 reader_scalar_source and signer_consumer_cuts boundaries.
CONTROL = {
    "Uniform2752CertificateReduced": ["certificate_reduced"],
    "Images2752": ["images2752", "images2752_signature", "images2752_bytes"],
}
SHARED = {
    "Uniform2752NoncePaidBase": ["paidBase_ft", "paidBase_fs", "paidBase_fb", "paidBase_fo"],
    "Uniform2752ReaderRecord": ["fixedFactors"],
    "SignLogCompleteAssembly2752": ["scope_retained_transfer", "scope_log"],
    "Uniform2752ReaderLog": ["log_book_sub"],
    "SignLogInstalledGridMean2752": ["installed_eq"],
    "Uniform2752ReaderTags": ["lost_nn", "lost_small"],
    "Uniform2752ReaderAtoms": ["bill_mean"],
}
THIN = SHARED | {
    "ReaderMeasureRep2752": ["prepared_direct"],
    "Uniform2752ReaderPanels": ["panels_service"],
}

SHIFT = THIN | {
    "Uniform2752ReaderCoverage": ["covers"],
    "Uniform2752ReaderIncidence": ["guard"],
    "Uniform2752ReaderEmpty": ["quote_history"],
}
WITH_LENGTH = SHIFT | {"Uniform2752CoupledService": ["len_eq"]}
PAID = "Uniform2752NoncePaidBase"
ALT = {k: v for k, v in WITH_LENGTH.items() if k != PAID} | {
    "Uniform2752ReaderDrawSplitLog": ["spTop", "spSuffix", "spBranch", "spOwner"],
    "Uniform2752ReaderShortListsLog": ["inactive"],
}
KEEP = [
    "Top2752KeygenTieFull", "SignLogCode2752", "SignLogOwnerRows2752",
    "SignLogCapMomentTraceData2752", "SignLogCapMomentLift2752",
    "SignLogCapReserveWitness2752", "SignLogCapMeterPrice2752",
    "SignLogCapLowerSupply2752", "SignLogCapMomentFreshConcrete2752",
]
OWNER = "SignLogOwnerComplete2752"
WALK = "Uniform2752CertificateOwnerWalk"
PRICE = "Uniform2752CertificatePrice"
WITNESS = "SignLogCapMomentWitness2752"
FIRST = "SignLogA5FirstReturn2752"


def analyze(edges, roots, r4, bodies):
    def name(suffix):
        m, = [m for m in edges if m.endswith(suffix)]
        return m

    def reach(add=(), block=(), detach=False, start=None):
        todo = list(roots if start is None else start) + list(add)
        seen = set()
        while todo:
            m = todo.pop()
            if m not in seen and m not in block:
                seen.add(m)
                todo.extend(i for i in edges[m] if not (detach and m == WITNESS and i == FIRST))
        return seen

    def row(label, nodes):
        print(label, len(nodes), sum(r4.get(m, 0) for m in nodes), sum(bodies.get(m, 0) for m in nodes))

    full = reach()
    assert set(KEEP) <= full and FIRST in edges[WITNESS]
    row("full", full)
    five = set().union(*inventory.old.PROVIDERS.values())
    split = five | {name("Uniform2752S1bCheckFast")}
    broad = split | {name("OutsideTripleOwnerKeepTotal"), name("ChainWarmFour"), name("JointShiftDeck")}
    support = [name("Uniform2752"+s) for s in ("RetainedFrontWalkFast", "RetainedFrontUnivMenuAll",
                                              "RetainedFrontMenuBridge", "FrontSplit")]
    more = support + [name("OutsideTripleEdgePrice"), name("OutsideTripleInteriorCell")]
    original = full - reach(more, broad)
    row("five", full - reach(block=five))
    row("broad", original)
    row("sweep", full - reach(more+[name("Uniform2752SweepDonor")], broad))
    parts = []
    for key in "HLBKC":
        group = full - reach(block=inventory.old.PROVIDERS[key])
        row(key, group)
        parts.append(group)
    assert sum(map(len, parts)) == len(set.union(*parts))
    five_cut = full - reach(block=five)
    row("shared", five_cut - set.union(*parts))
    front_cut = full - reach(support, split)
    assert five_cut <= front_cut <= original
    row("split", front_cut - five_cut)
    row("warm", original - front_cut)
    for label, extra in [
        ("sweep", [name("Uniform2752SweepDonor")]),
        ("low", ["Uniform2752LateDirectLow345", "Uniform2752LateDirectLow6"]),
        ("narrow", [inventory.old.NARROW]),
    ]:
        returned = original & reach(more + extra, broad)
        row("return-"+label, returned)
        for part, group in zip("HLBKC", parts):
            if group & returned:
                row(label+"-"+part, group & returned)
        row(label+"-shared", returned & (five_cut - set.union(*parts)))
        row(label+"-split", returned & (front_cut - five_cut))
        assert not returned & (original - front_cut)
    if PAID in roots:
        def signer(extra):
            return reach(KEEP + [PRICE] + list(extra), {OWNER, WALK}, True, CONTROL)

        base = reach(start=CONTROL)
        loss = base - signer([])
        restored = loss & signer(WITH_LENGTH)
        assert restored == loss & signer([PAID]) == loss & signer(THIN)
        assert not loss & signer(ALT)
        assert not loss & signer(set(WITH_LENGTH) - {PAID})
        row("reader-only", full - base)
        row("reader-restore", restored)
        row("reader-drop", full - reach(start=CONTROL | ALT))
        row("supplier-added", reach(start=CONTROL | ALT) - full)
        paid, top = edges[PAID]
        a, b = (loss & signer([m]) for m in (paid, top))
        assert not a & b and a | b == restored
        for m in [paid, top] + edges[paid] + edges[top]:
            row(m, loss & signer([m]))
        row("focused-calls", loss & signer(["ReaderFocusedPrepared2752"]) & signer(["R3uCalls2752"]))
        boot = ["SignLog"+s+"2752" for s in ("IndexedBootReturned", "IndexedBootFrame",
                                              "PhysicalBoot", "HT3LeafReturned")]
        assert set(boot) <= signer([])
    if roots == CONTROL | ALT:
        for m in edges[PAID] + ["ReaderFocusedPrepared2752", "R3uCalls2752"]:
            live = reach(KEEP + [PRICE, m], {OWNER, WALK}, True)
            row("alt-keep-"+m, full - live)
            # These imports outside the shake have no Alt price yet.
            print("outside-alt-"+m, len(live - full))
    # Which existing pieces can a replacement cite within its allowance?
    partial = ["A5Joint", "RetainedWalk", "OwnerReferenceCarry", "CapWalkInit"]
    for suffix in partial + ["A5Actual", "A5Retry", "OwnerPhysical", "OwnerPhysicalRows",
                             "RetainedIssueBoot", "S11Complete", "S11Owner"]:
        keep = KEEP + [PRICE, "SignLog"+suffix+"2752"]
        row("keep-"+suffix, full - reach(keep, {OWNER, WALK}, True))
    for tag, remove, detach, extra in [
        ("partial", {OWNER, WALK}, True, ["SignLog"+s+"2752" for s in partial]),
        ("original", {OWNER, WALK}, False, []),
        ("owner", {OWNER}, True, []),
        ("walk", {WALK}, True, []),
        ("both", {OWNER, WALK}, True, []),
        ("first", {OWNER, WALK}, True, [FIRST]),
        ("stop", {OWNER, WALK}, True, ["SignLogA5Stopped2752"]),
        ("kept", {OWNER, WALK}, True, ["SignLogS11Owner2752", "SignLogCapWalkInit2752"]),
    ]:
        keep = KEEP + [PRICE] + extra
        cut = full - reach(keep, remove, detach)
        joint = full - reach(keep+more, broad | remove, detach)
        row(tag, cut)
        row(tag+"-joint", joint)
        row(tag+"-overlap", original & cut)
        row(tag+"-extra", joint - (cut | original))
        row(tag+"-restored", (cut | original) - joint)


def run(cases, screen):
    tree = subprocess.check_output(["git", "merge-tree", "--write-tree", BASE, CERT], text=True).strip()
    assert tree == TREE
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("tools/pack2752", "tools/decl_shake", "generators/MinSyntaxR1",
                     "generators/Base85PackR3", "generators/ReaderPack41"):
            path = root / (name+".py")
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(inventory.blob(name+".py", PACKER))
        sys.path.insert(0, str(root / "tools"))
        import decl_shake as shaker
        import pack2752

        loader = shaker.SourceLoader(tree, None)
        try:
            parsed = shaker.build_closure(loader, list(CONTROL | WITH_LENGTH | ALT))
        finally:
            loader.close()
        for m, ds in (CONTROL | WITH_LENGTH | ALT).items():
            for decl in ds:
                assert any(decl in b.names+b.full_names for b in parsed[m].blocks), (m, decl)
        edges = {m: [n for n in p.imports if n in parsed] for m, p in parsed.items()}
        for label, roots in cases:
            # Preserve the loader order of the two matched experiments.
            todo = deque(CONTROL | WITH_LENGTH | (ALT if label == "alt" else {}))
            graph = {}
            while todo:
                m = todo.popleft()
                if m not in graph:
                    graph[m] = parsed[m]
                    todo.extend(edges[m])
            todo.extend(roots)
            keep = set()
            while todo:
                m = todo.pop()
                if m not in keep:
                    keep.add(m)
                    todo.extend(edges[m])
            graph = {m: p for m, p in graph.items() if m in keep}
            emitted = shaker.shake(graph, list(roots), sum(roots.values(), []))["emitted"]
            sizes = {m: len(s.encode()) for m, s in emitted.items()}
            print(label, len(graph), len(emitted), sum(sizes.values()))
            stage = root / label
            for m, text in emitted.items():
                f = stage.joinpath(*m.split(".")).with_suffix(".lean")
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text)
            bodies = inventory.measure(stage, pack2752, PACKER)
            screen(edges, roots, sizes, bodies)


if __name__ == "__main__":
    run([("length", CONTROL | WITH_LENGTH), ("base", CONTROL), ("alt", CONTROL | ALT)], analyze)
