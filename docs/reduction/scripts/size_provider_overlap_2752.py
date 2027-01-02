"""Price provider cuts on one two-root graph, with explicit retained imports."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parent))
from size_entry_edges_2752 import ROOT, graph

PIN = "fd9c27ff721fab7e5b86e1c5c6ff03b93525a128"
ROOTS = (ROOT, "Images2752")
PROVIDERS = {
    "H": ["Uniform2752HeavyInputs2752"],
    "L": ["Uniform2752LatePort"],
    "B": ["SourceLowBridge2752", "SourceLowLoad06_2752", "SourceLowLoad10_2752", "SourceLowLoad20_2752"],
    "K": ["Uniform2752FinalPProductRankSlicesAll"],
    "C": ["Uniform2752FinalPProductScalarAllV2"],
}
POOLED = "Uniform2754ChainLateProofDpPooledCore"
LOW = "Uniform2752LateDirectLow"
SAT = "Uniform2754ChainLateProofSatDirect"
NARROW = "Uniform2752SecurityInputsNarrow"


def inventory():
    edges, raw = {}, {}
    for root in ROOTS:
        deps, sizes = graph(PIN, root)
        edges.update(deps)
        raw.update(sizes)
    return edges, raw


def report(edges, raw, shaken):
    def size(nodes):
        return len(nodes), sum(raw[m] for m in nodes), sum(shaken.get(m, 0) for m in nodes)

    def reach(roots, omitted="", extra=()):
        blocked = {m for key in omitted for m in PROVIDERS[key]} | set(extra)
        seen = set()
        todo = list(roots)
        while todo:
            mod = todo.pop()
            if mod not in seen and mod not in blocked:
                seen.add(mod)
                todo.extend(edges[mod])
        return seen

    all_keys = "".join(PROVIDERS)
    full = reach(ROOTS)
    assert full == raw.keys() and shaken.keys() <= full
    print("baseline", size(full))
    for family in ("ColData", "ColGroups", "SetsData", "ShortData", "BinsData"):
        print(family, size({m for m in full if m.startswith("Uniform2752InteriorBandSieve"+family)}))
    for prefix in ("Uniform2752LowTables", "Uniform2752TopTables", "Uniform2752ChildRepairTree",
                   "Uniform2752InteriorBandTicks_q"):
        print(prefix, size({m for m in full if m.startswith(prefix)}))
    cuts = {}
    for i in range(1, len(PROVIDERS)+1):
        for choice in combinations(PROVIDERS, i):
            key = "".join(choice)
            lost = full - reach(ROOTS, key)
            prior = set().union(*(nodes for k, nodes in cuts.items() if set(k) <= set(key)))
            if lost - prior:
                cuts[key] = lost - prior
    whole = full - reach(ROOTS, all_keys)
    assert sum(map(len, cuts.values())) == len(whole)
    for key, nodes in cuts.items():
        print(key, size(nodes))
    print("all", size(whole))
    shared = cuts["HL"] | cuts["LB"] | cuts["HLB"]
    print("shared", size(shared))
    print("low input", size(whole - reach(["Uniform2752LateDirectLow345", "Uniform2752LateDirectLow6",
                                            NARROW], all_keys)))
    print("direct only", size(full - reach(ROOTS, extra=["LateDirectChecked"])))
    for keep in ([POOLED], [SAT], [LOW], [LOW, NARROW]):
        retained = reach(keep, all_keys)
        print("keep", "+".join(keep), size(whole - retained), "shared left", size(shared - retained))
    for provider in (POOLED, SAT, LOW):
        print("imports", provider, size(whole & reach([provider], all_keys)))
    prefix = "Uniform2754ChainPrefixProofPooledCore"
    assert edges[prefix] == ["Uniform2754ChainPrefixProofFinalCost"]
    edges[prefix] = ["Uniform2754ChainLateProofSplit"]
    print("split alone", size(full - reach(ROOTS)))
    for provider in (POOLED, SAT, LOW):
        print("split imports", provider, size(whole & reach([provider], all_keys)))


def main():
    edges, raw = inventory()
    with TemporaryDirectory() as out:
        subprocess.run([sys.executable, "-IB", "tools/decl_shake.py", "--roots", *ROOTS,
                        "--out-dir", out, "--json", "--git-ref", PIN, "--root-decls",
                        "certificate_reduced", "images2752", "images2752_signature", "images2752_bytes"],
                       stdout=subprocess.DEVNULL, check=True)
        base = Path(out) / "src"
        shaken = {".".join(p.relative_to(base).with_suffix("").parts): p.stat().st_size
                  for p in base.rglob("*.lean")}
        report(edges, raw, shaken)


if __name__ == "__main__":
    main()
