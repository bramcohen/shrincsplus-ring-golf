"""Measure the wider S9 import closure with the CH15 proof overlays."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

import Uniform2754ChainFootprint as ledger
import Uniform2754ChainFootprintEmit as emit
import Uniform2754ChainFootprintPanels as panels
import Uniform2754ChainFootprintRows as rows


def project(symbolic: Path | None = None, pack: bool = False, *, compact: bool = False,
            catalogues: bool = False, additions: Path | None = None,
            all_added: bool = False, extra_roots: tuple[str, ...] = (),
            stream_cuts: bool = False,
            history: str | None = None, literal_count: int = 0,
            series: bool = False, archive: bool = False, moments: bool = False,
            caps: bool = False, lists: bool = False, job_checks: bool = False,
            branches: bool = False, bands: bool = False, packets: bool = False,
            terminals: bool = False, runs: bool = False,
            stage_path: Path | None = None, stage_roots: tuple[str, ...] = (),
            stage_tables: bool = False, verify_stage: bool = False) -> dict:
    g = ledger.Graph()
    supplement = {}
    if additions is not None:
        supplement = {p.stem: p for p in additions.glob("Uniform2754*.lean")}
        if not supplement:
            raise ValueError("no additional source files")
        g.files.update(supplement)
    history, repair, excluded = ledger.production_roots(g.files, history)
    roots = ledger.S9 + [ledger.PANEL + f"Load{q}" for q in panels.LOADS] + ledger.WIDER + repair
    if stream_cuts:
        import Uniform2754ChainFootprintImports as cuts
        extra_roots = (*extra_roots, *cuts.PREFERRED)
    for name in extra_roots:
        if name not in g.files:
            raise ValueError(f"unknown additional root {name}")
        if name in excluded:
            raise ValueError(f"excluded production root {name}")
        roots.append(name)
    if all_added:
        if not supplement:
            raise ValueError("use --all-added with --additions")
        roots.extend(m for m in sorted(supplement)
                     if m not in excluded and not m.startswith((ledger.PANEL + "Prod", rows.PREFIX)))
    if catalogues:
        import Uniform2754ChainFootprintHist as hist
        directory = additions if any(m.startswith(hist.PREFIX) for m in supplement) else hist.ROOT
        hist_sources, _ = hist.transform(directory)
        if set(hist_sources) != {m for m in g.files if hist.NAME.fullmatch(m)}:
            raise ValueError("supply all catalogue modules from one revision")
        roots.extend(hist_sources)
    views = {}

    def record(label: str):
        view = g.closure(roots)
        views[label] = ledger.describe(view)
        if pack:
            views[label]["packing"] = ledger.packing(g, view)
        return view

    ledger.overlays(g)
    generated = ledger.add_pages(g)
    for path, src in emit.data_for(emit.EXTRA).items():
        g.add(Path(path).stem, src)
    g.add(emit.LOW + "Vector", emit.vector())
    if symbolic is None:
        from Uniform2754ChainSymbolic import modules
        replacements = dict(modules())
    else:
        replacements = {name: ledger.raw(symbolic / f"{name}.lean")
                        for name in ("Uniform2754ChainRimAccepted", "Uniform2754ChainRimPanel")}
    if set(replacements) != {"Uniform2754ChainRimAccepted", "Uniform2754ChainRimPanel"}:
        raise ValueError("unexpected symbolic replacements")
    for name, src in replacements.items():
        g.add(name, src)
    base = record("symbolic")
    for key in panels.ALL:
        name, src = panels.original(*key)
        if panels.normalize(g.body(name).decode("utf8")) != panels.normalize(src):
            raise ValueError(f"selected panel source differs for {name}")
        g.add(*panels.page(*key))
    record("pages")
    literal_modules = rows.overlay()
    for name, src in literal_modules.items():
        if name.startswith("Alias29") and g.body(name).decode("utf8") != rows.original(name):
            raise ValueError(f"selected Alias29 source differs for {name}")
        g.add(name, src)
    separate = record("separate")
    for q in panels.LOADS:
        name, src = panels.grouped(q)
        if g.body(name).decode("utf8") != panels.joins.source(q):
            raise ValueError(f"selected load join differs for {name}")
        g.add(name, src)
    grouped = record("grouped")
    if any(name.startswith(ledger.PANEL + "Prod") for name in grouped):
        raise ValueError("a grouped page is still separately imported")
    required = set(literal_modules) | {panels.HELPER} | set(replacements)
    if not required <= separate.keys() & grouped.keys():
        raise ValueError("a required overlay is unreachable")
    for view in (base, separate, grouped):
        if any(emit.LOW + n in view for n in ("Matrix", "Upper")):
            raise ValueError("retired paired-low tables are reachable")

    def apply(label: str, delta: dict[str, str]):
        for m, text in delta.items():
            if m.startswith(rows.PREFIX) and m in g.changed and g.body(m) != text.encode("utf8"):
                raise ValueError(f"conflicting helpers for {m}")
            g.add(m, text)
        active = record(label)
        if not delta.keys() <= active.keys():
            raise ValueError(f"unreachable overlay modules in {label}")

    if compact:
        import Uniform2754ChainFootprintCost as cost
        import Uniform2754ChainFootprintLayout as layout
        import Uniform2754ChainFootprintPlanes as planes
        for label, family, count in (("cost", cost, 8), ("layout", layout, 6), ("planes", planes, 6)):
            for i in range(count):
                name = family.BASE + str(i)
                if g.body(name).decode("utf8") != family.source(i):
                    raise ValueError(f"selected table differs for {name}")
            apply(label, family.overlay())
    if catalogues:
        for name in hist_sources:
            if g.body(name) != ledger.raw(directory / f"{name}.lean"):
                raise ValueError(f"selected catalogue differs for {name}")
        apply("catalogues", {**hist.helpers(), **hist_sources})
    result = {"extra_roots": sorted(set(extra_roots)), "repair_roots": len(repair),
              "page_generation": generated, "fallback": sorted(g.fallback), "views": views}
    if stream_cuts:
        report, _ = cuts.measure(g, roots)
        record("stream_cuts")
        if views["stream_cuts"]["bytes"] != report["after"]["bytes"]:
            raise ValueError("import projection mismatch")
        result["stream_cuts"] = report
    if series:
        import Uniform2754ChainFootprintSeries as q
        if g.get(q.BASE).digest != q.BASE_HASH:
            raise ValueError("SmallBase differs from the validated source")
    if literal_count:
        import Uniform2754ChainFootprintBackrefs as literals
        if not 1 <= literal_count <= len(literals.TABLES):
            raise ValueError("invalid literal table count")
        g.add(literals.HELPER, ledger.raw(literals.ROOT / f"{literals.HELPER}.lean"))
        selected = []
        for i in range(literal_count):
            name, src = literals.generate(i)
            if g.body(name) != literals.original(name).encode("utf8"):
                raise ValueError(f"selected literal table differs for {name}")
            g.add(name, src)
            selected.append(name)
            if i+1 in (2, 4, 9, literal_count):
                view = record(f"literals_{i+1}")
                if not {*selected, literals.HELPER} <= view.keys():
                    raise ValueError("unreachable literal tables")
        result["literal_tables"] = selected
    if series:
        tables = q.overlay()
        for name in tables:
            if name != q.HELPER and g.body(name) != q.raw(name):
                raise ValueError(f"selected series table differs for {name}")
        apply("series", tables)
    if archive:
        import Uniform2754ChainFootprintArchive as ar
        for name, raw in ar.inputs().items():
            if ledger.raw(g.files[name]) != raw:
                raise ValueError(f"selected archive page differs for {name}")
        archive_files = ar.modules()
        count, size = ar.verify(archive_files)
        apply("archive", {n: src.decode("utf8") for n, src in archive_files.items()})
        if ar.base.PACK in g.closure(roots):
            raise ValueError("retired Store decoder still reachable")
        result["archive"] = {"literals": count, "bytes": size}
    if moments:
        if not compact:
            raise ValueError("use --compact for the prior Layout overlay")
        import Uniform2754ChainFootprintMoments as moment
        if g.body(moment.ALPHABET).decode("utf8") != moment.alphabet():
            raise ValueError("selected alphabet differs from the Moment input")
        for i in range(6):
            if ledger.raw(g.files[moment.BASE + str(i)]).decode("utf8") != moment.source(i):
                raise ValueError("selected row table differs from the Moment input")
        apply("moments", moment.overlay())
        if layout.HELPER in g.closure(roots):
            raise ValueError("retired Layout decoder still reachable")
    if caps:
        import Uniform2754ChainFootprintCaps as cap
        active = g.closure(roots)
        inputs = {n: g.body(n).decode("utf8") for n in active if cap.BASE.fullmatch(n)}
        converted = cap.overlay(inputs)
        apply("caps", converted)
        result["caps"] = {"jobs": sorted(inputs),
                          "sides": sum(t.count("def caps") for t in inputs.values()),
                          "before": sum(len(s.encode()) for s in inputs.values()),
                          "after": sum(len(s.encode()) for s in converted.values())}
    if lists:
        import Uniform2754ChainFootprintLists as prices
        for name in prices.NAMES:
            if g.body(name).decode("utf8") != prices.original(name):
                raise ValueError(f"selected price table differs for {name}")
        apply("lists", prices.overlay())
    if job_checks:
        if not caps:
            raise ValueError("use --caps before --job-checks")
        import Uniform2754ChainFootprintJobs as jobs
        active = g.closure(roots)
        candidates = {n: g.body(n).decode("utf8") for n in active if n.startswith(cap.PREFIX)}
        converted = jobs.overlay(candidates)
        apply("job_checks", converted)
        result["job_checks"] = {"proofs": sum(bool(jobs.PROOF.fullmatch(n)) for n in candidates),
                                "before": sum(len(s.encode()) for s in candidates.values()),
                                "after": sum(len(s.encode()) for s in converted.values())}
    if branches:
        import Uniform2754ChainFootprintBranches as branches_proofs
        for name, original in branches_proofs.originals().items():
            if g.body(name).decode("utf8") != original:
                raise ValueError(f"selected branches input differs for {name}")
        apply("branches", branches_proofs.overlay())
    if bands:
        import Uniform2754ChainFootprintBands as bands_proofs
        for name, original in bands_proofs.originals().items():
            if g.body(name).decode("utf8") != original:
                raise ValueError(f"selected bands input differs for {name}")
        apply("bands", bands_proofs.overlay())
    if packets:
        import Uniform2754ChainFootprintPackets as packets_proofs
        for name, original in packets_proofs.originals().items():
            if g.body(name).decode("utf8") != original:
                raise ValueError(f"selected packets input differs for {name}")
        apply("packets", packets_proofs.overlay())
    if terminals:
        import Uniform2754ChainFootprintTerminals as terminals_proofs
        for name, original in terminals_proofs.originals().items():
            if g.body(name).decode("utf8") != original:
                raise ValueError(f"selected terminals input differs for {name}")
        apply("terminals", terminals_proofs.overlay())
    if runs:
        import Uniform2754ChainFootprintRuns as runs_proofs
        for name, original in runs_proofs.originals().items():
            if g.body(name).decode("utf8") != original:
                raise ValueError(f"selected runs input differs for {name}")
        apply("runs", runs_proofs.overlay())
    result["history"] = ledger.history_info(g.closure(roots), history, excluded)
    if stage_path is not None:
        from Uniform2754ChainFootprintStage import stage
        if stage_tables and stage_roots:
            raise ValueError("choose table roots or explicit stage roots")
        if stage_tables and not literal_count:
            raise ValueError("--stage-tables needs a positive --literal-count")
        selected = result["literal_tables"] if stage_tables else list(stage_roots or roots)
        if not set(selected) <= g.closure(roots).keys():
            raise ValueError("stage roots must be reachable in the final measured view")
        result["stage"] = stage(g, selected, stage_path, verify_stage)
    elif stage_roots or stage_tables or verify_stage:
        raise ValueError("provide --stage with a directory for the sources")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--symbolic", type=Path,
                        help="directory from Uniform2754ChainSymbolic.py if unavailable here")
    parser.add_argument("--packing", action="store_true", help="also estimate grouped header savings")
    parser.add_argument("--compact", action="store_true",
                        help="measure the cost, layout and dense plane reductions")
    parser.add_argument("--catalogues", action="store_true",
                        help="include every HistU module and apply rank-catalogue regeneration")
    parser.add_argument("--additions", type=Path,
                        help="additional Uniform2754 Lean inputs beside the current revision")
    parser.add_argument("--all-added", action="store_true",
                        help="also root all additions except helpers and replaced panel leaves")
    parser.add_argument("--root", action="append", default=[],
                        help="add one module to the root union (repeatable)")
    parser.add_argument("--history", choices=ledger.HISTORIES,
                        help="select one history schedule, keeping all transitive imports")
    parser.add_argument("--stream-cuts", action="store_true",
                        help="root the preferred five streams and project import-only changes")
    parser.add_argument("--series", action="store_true",
                        help="reconstruct SmallQ1 through SmallQ28 from their terminal rows")
    parser.add_argument("--archive", action="store_true",
                        help="use the predictive compact Store pages and their decoder")
    parser.add_argument("--moments", action="store_true",
                        help="regenerate the Layout pages from Alias29Alphabet after --compact")
    parser.add_argument("--caps", action="store_true",
                        help="compact the cap declarations of sixteen-bit endpoint jobs")
    parser.add_argument("--lists", action="store_true",
                        help="compact the six decimal ledger and search tables")
    parser.add_argument("--job-checks", action="store_true",
                        help="use one template for the endpoint theorems after --caps")
    parser.add_argument("--branches", action="store_true",
                        help="share the complete Tree.test command sequences")
    parser.add_argument("--bands", action="store_true",
                        help="generate the chunks and stacked proofs for 171 spill bands")
    parser.add_argument("--packets", action="store_true",
                        help="encode the GatherPool trios and retain every kernel check")
    parser.add_argument("--terminals", action="store_true",
                        help="generate SmallUpper bands, end tables and loads two through eight")
    parser.add_argument("--runs", action="store_true",
                        help="encode consecutive PairedLow masks and regenerate stage and interval proofs")
    parser.add_argument("--literal-count", type=int, default=0,
                        help="also compact the first N pinned literal tables")
    parser.add_argument("--stage", type=Path, help="write the final view and manifest to a new directory")
    parser.add_argument("--stage-root", action="append", default=[],
                        help="stage just the closure of these modules in the final view (repeatable)")
    parser.add_argument("--stage-tables", action="store_true",
                        help="stage only the selected literal tables and their dependencies")
    parser.add_argument("--verify-stage", action="store_true",
                        help="compare with an existing stage without writing any files")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    result = project(args.symbolic, args.packing, compact=args.compact, catalogues=args.catalogues,
                     stage_path=args.stage, stage_roots=tuple(args.stage_root),
                     stage_tables=args.stage_tables, verify_stage=args.verify_stage,
                     additions=args.additions, all_added=args.all_added,
                     extra_roots=tuple(args.root), stream_cuts=args.stream_cuts,
                     series=args.series, archive=args.archive, moments=args.moments,
                     caps=args.caps, lists=args.lists, job_checks=args.job_checks,
                     branches=args.branches, bands=args.bands, packets=args.packets,
                     terminals=args.terminals, runs=args.runs,
                     history=args.history, literal_count=args.literal_count)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
        return
    if "stage" in result:
        print("Verified stage", result["stage"])
    print("History", result["history"]["choice"], "required imports", *result["history"]["required_imports"])
    print("View, modules, bytes, room under 32 MiB, SHA-256")
    for label, info in result["views"].items():
        print(label, info["modules"], info["bytes"], info["room"], info["sha256"])
        if args.packing:
            print("  groups of 16", info["packing"]["models"][16])


if __name__ == "__main__":
    main()
