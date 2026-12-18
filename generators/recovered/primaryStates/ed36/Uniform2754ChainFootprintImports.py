"""Measure or emit import-only changes for the FinalStreamEvidence21 closure."""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re

import Uniform2754ChainFootprint as ledger

STREAM = "Uniform2754FinalStreamEvidence21"
PREFERRED = (STREAM, "Uniform2754FinalStreamLaws21", "Uniform2754FinalFlagVisit21",
             "Uniform2754FinalStreamHigh21", "Uniform2754FinalSelector21")
# SHA-256 of each selected source with LF endings and its new direct imports.
# The suffix after the import block must be identical byte for byte.
CHANGES = {
    "Alias29SrSpec": (
        "acf799c95c546ea9154e04728da7a19b090b351cd7a32e54359b8a8c87a90304",
        # SrShared.SrAt uses ad from SrSort for the machine offsets.
        ["Alias29SrSort"]),
    "Alias29JointWord": (
        "d90045dbb62f6f3c8b19b12d45dbc786aaa72d35fcb4c979b8763cdeac3a0c9d",
        ["Alias29PreTools"]),
    # Ranks used to obtain the list access lemmas transitively through SrChain.
    "Alias29ColumnFamilyRanks": (
        "c3bb7b7d8a4117f03e0ff93cd557cb08a916c6fd5f6cb6d6e3f9034577fd58ca",
        ["Mathlib.Data.List.GetD", "Alias29ColumnFamilyBounds"]),
    "Alias29ColumnSaltRefresh": (
        "b18dcbec1c52ef3c0490eeaa8f2aef42cfa14fc5ae13ff773f1f1aa731621b9d",
        ["Alias29ColumnSaltLoop", "Alias29ColumnWeave", "Alias29ColumnSaltWeave",
         "Alias29ColumnSync"]),
    "Alias29ColumnFamilyInvariant": (
        "09a9ff8c79b46dd05a096a050289453300f3ba7a2ac45fba67e3ff1e42d267fa",
        ["Alias29ColumnFamilySource", "Alias29ColumnHiddenSeed", "Alias29ColumnSaltRefresh"]),
    "Alias29SrChoice": (
        "ce6c9c595227763a0db521190a9278bcc40b6989dfd04ae7f42c362c879e0362",
        ["Alias29SrClean"]),
}
HEADER = re.compile(rb"(?:import [A-Za-z0-9_.]+\n)+")


def overlay(g: ledger.Graph) -> dict[str, str]:
    modules = {}
    for name, (digest, imports) in CHANGES.items():
        src = g.body(name)
        if hashlib.sha256(src).hexdigest() != digest:
            raise ValueError(f"unreviewed source revision for {name}")
        old = HEADER.match(src)
        if old is None:
            raise ValueError(f"missing import block for {name}")
        head = "".join(f"import {d}\n" for d in imports).encode("ascii")
        new = head + src[old.end():]
        if HEADER.sub(old[0], new, count=1) != src:
            raise ValueError(f"changes outside the import block in {name}")
        modules[name] = new.decode("utf8")
    return modules


def measure(g: ledger.Graph, roots: list[str]) -> tuple[dict, list[str]]:
    """Install the overlay in this in-memory graph and count shared modules once."""
    before = g.closure(roots)
    changes = overlay(g)
    if not changes.keys() <= before.keys():
        raise ValueError("include the stream root or every revised module")
    for name, src in changes.items():
        g.add(name, src)
    after = g.closure(roots)
    if not changes.keys() <= after.keys():
        raise ValueError("a changed module became unreachable")
    if ("Alias29SrShared" in after and
            "Alias29SrSort" not in g.closure(["Alias29SrShared"])):
        raise ValueError("SrShared needs ad from SrSort")
    # ColumnSync already supplies Projection.Starts on the preferred roots.
    # Each caller needs it within its own import closure.
    if "Alias29ColumnSync" not in g.closure(["Alias29ColumnSaltRefresh"]):
        raise ValueError("SaltRefresh needs Projection.Starts from ColumnSync")
    # This caller genuinely needs Tree.sharedPhysical through SrVerified.
    if ("Alias29ColumnChosenKey" in after and
            "Alias29SrVerified" not in g.closure(["Alias29ColumnChosenKey"])):
        raise ValueError("ChosenKey needs the physical verification route")
    dropped = sorted(before.keys() - after.keys())
    added = sorted(after.keys() - before.keys())
    old_size = sum(x.size for x in before.values())
    new_size = sum(x.size for x in after.values())
    removed = sum(before[n].size for n in dropped)
    introduced = sum(after[n].size for n in added)
    header_gain = sum(before[n].size - after[n].size for n in changes)
    if old_size - new_size != removed - introduced + header_gain:
        raise ValueError("size reconciliation failed")

    order = TopologicalSorter({m: after[m].imports for m in sorted(after)}).static_order()
    touched = set()
    replay = []
    for name in order:
        if name in changes or touched.intersection(after[name].imports):
            touched.add(name)
            replay.append(name)
    result = {
        "roots": sorted(set(roots)),
        "before": {"modules": len(before), "bytes": old_size},
        "after": {"modules": len(after), "bytes": new_size},
        "dropped": dropped, "dropped_bytes": removed, "added": added, "added_bytes": introduced,
        "header_saving": header_gain, "net_saving": old_size-new_size,
        "replay": replay,
        "changes": {n: {"source": before[n].digest, "overlay": after[n].digest,
                        "old": before[n].imports, "new": after[n].imports}
                    for n in changes},
    }
    return result, replay


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--preferred", action="store_true", help="include all five preferred dd5d09bc roots")
    p.add_argument("--root", action="append", default=[], help="include another root in the union")
    p.add_argument("--source", type=Path, help="supplement the selected Uniform2754 sources")
    p.add_argument("--out", type=Path, help="new or empty output directory")
    p.add_argument("--affected", action="store_true", help="also emit every affected importer")
    p.add_argument("--check", action="store_true", help="recheck the changes and every affected importer")
    p.add_argument("--json", action="store_true")
    args = p.parse_args()
    if (args.check or args.affected) and not args.out:
        p.error("--check and --affected require --out")
    g = ledger.Graph()
    if args.source:
        if not args.source.is_dir():
            p.error("--source needs a directory of Lean source files")
        g.files.update({f.stem: f for f in args.source.glob("Uniform2754*.lean")})
    roots = list(PREFERRED if args.preferred else (STREAM,)) + args.root
    for root in roots:
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", root):
            p.error("unexpected module name")
    result, plan = measure(g, roots)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        for k in ("before", "after"):
            print(k, result[k]["modules"], "modules", result[k]["bytes"], "bytes")
        print("saved", result["net_saving"], "bytes including the new import blocks")
        print("affected", len(plan), "modules including the changes")
    if not args.out:
        return
    dest = args.out.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        p.error("--out must be a new or empty directory")
    dest.mkdir(parents=True, exist_ok=True)
    files = {}
    for n in plan:
        if n not in CHANGES and not (args.affected or args.check):
            continue
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n):
            p.error(f"the warm verifier needs a flat module name for {n}")
        files[n] = g.body(n).decode("utf8")
        with (dest / f"{n}.lean").open("xb") as f:
            f.write(files[n].encode("utf8"))
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, files)


if __name__ == "__main__":
    main()
