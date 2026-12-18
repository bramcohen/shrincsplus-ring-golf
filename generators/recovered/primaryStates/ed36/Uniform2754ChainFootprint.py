"""Count reachable Lean source bytes before and after the S9 overlays.

No installed proof files are rewritten. All graphs use the repository import
selection with an explicit, reported fallback for unindexed trade siblings.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import Uniform2754ChainCompactHigh as high
import Uniform2754ChainFootprintEmit as emit
import Uniform2754ChainStorePackEmit as pack
import uniform2754_join_pages as join
import uniform2754_panel_production as panels
import uniform2754_panel_terminal as terminal
import uniform2754_terminal_tables as tables

ROOT = emit.ROOT
PROJECT = ROOT.parents[3]
PUBLIC = {"Mathlib", "ToMathlib", "VCVio", "RiscvZkvm", "Batteries", "Lean", "Init", "Std",
          "ShrincsGolf"}
IMPORT = re.compile(rb"(?m)^\s*(?:public\s+)?import\s+([\w.]+)")
PREFIX = "Uniform2754"
HEADER = "import Uniform2754RimArithmeticFusionCompleted34\n"
PANEL = PREFIX + "SmallPanel"
S9 = [PANEL + "Checked"]
WIDER = [PREFIX + k for k in ("ChainRimLedger", "SmallPinLedger", "SmallDueApply")]
CAP = 32 * 2**20


def raw(p: Path) -> bytes:
    return p.read_bytes().replace(b"\r\n", b"\n")


@dataclass(frozen=True)
class Source:
    size: int
    digest: str
    imports: tuple[str, ...]

    @classmethod
    def parse(cls, b: bytes) -> Source:
        deps = {m.decode("ascii") for m in IMPORT.findall(b)}
        local = sorted(m for m in deps if m.split(".")[0] not in PUBLIC)
        return cls(len(b), hashlib.sha256(b).hexdigest(), tuple(local))


class Graph:
    def __init__(self):
        index = json.loads((PROJECT / "sources.json").read_bytes())
        self.files = {m: PROJECT / p for m, p in index.items()}
        self.files.update({p.stem: p for p in ROOT.glob(PREFIX + "*.lean")})
        self.fallback = set()
        self.entries = {}
        self.changed = {}

    def get(self, name: str) -> Source:
        if name not in self.entries:
            if name not in self.files:
                p = ROOT / (name + ".lean")
                if not p.is_file():
                    raise FileNotFoundError(f"unresolved local import {name}")
                self.files[name] = p
                self.fallback.add(name)
            self.entries[name] = Source.parse(raw(self.files[name]))
        return self.entries[name]

    def add(self, name: str, body: bytes | str) -> None:
        if isinstance(body, str):
            body = body.encode("utf8")
        self.entries[name] = Source.parse(body)
        self.changed[name] = body

    def body(self, name: str) -> bytes:
        return self.changed[name] if name in self.changed else raw(self.files[name])

    def closure(self, roots: list[str]) -> dict[str, Source]:
        pending = list(roots)
        seen = {}
        while pending:
            name = pending.pop()
            if name not in seen:
                seen[name] = self.get(name)
                pending.extend(seen[name].imports)
        tuple(TopologicalSorter({m: s.imports for m, s in seen.items()}).static_order())
        return seen


def overlays(g: Graph) -> None:
    for n, s in emit.data_for(emit.columns.LOADS).items():
        g.add(Path(n).stem, s)
    for n, s in emit.profiles().items():
        g.add(n, s)
    for n in pack.PARTS:
        source = raw(g.files[n])
        b = pack.encode(source)
        if pack.reconstruct(b) != source:
            raise ValueError(f"Store reconstruction failed for {n}")
        g.add(n, b)
    # The staging API writes just the 35 wrappers and three generated Q
    # modules here. Both shared helpers are already present in the index.
    metrics = json.loads((ROOT / (high.prefix + "Metrics.json")).read_bytes())
    with TemporaryDirectory(prefix="high-footprint-") as temp:
        dest = Path(temp)
        for q in (30, 34, 44):
            high.emit(q, dest)
        for p in dest.glob("*.lean"):
            g.add(p.stem, raw(p))
    for n, digest in metrics["staging"].items():
        if g.get(Path(n).stem).digest != digest:
            raise ValueError(f"staged high hash differs for {n}")


def add_pages(g: Graph) -> dict:
    counts = Counter()
    generated = Counter()
    for q in range(9, 29):
        pages = [panels.body(q, u, b) for u, b in join.pages(q) if b != 10]
        pages.extend([tables.table(q), terminal.terminal(q), (PANEL + f"Load{q}", join.source(q))])
        for name, expected in pages:
            if name not in g.files:
                g.add(name, expected)
                counts["projected"] += 1
                generated[family(name)] += len(expected.encode("utf8"))
            else:
                # Keep the committed form, including earlier option settings.
                actual = g.body(name).decode("utf8")
                if actual == expected:
                    counts["exact"] += 1
                elif actual == expected.replace("set_option Elab.async false\n", ""):
                    counts["earlier_options"] += 1
                else:
                    counts["other_published"] += 1
    return {"files": counts, "projected_bytes": generated}


def family(name: str) -> str:
    short = name.removeprefix(PREFIX)
    if short == "ChainColumns" or short.startswith("PairedLowRun"):
        return "PairedLowRun + Columns"
    if short == "SmallRegenerate" or short.startswith("PairedLowProfile"):
        return "Restored profiles"
    if short.startswith(("ChainCompactHigh", "PairedHighQ")):
        return "PairedHighQ + generators"
    if short.startswith(("ChainCompactStore", "ChainStorePack")):
        return "Store + decoder"
    for key in ("SmallPanelProd", "SmallPanelLoad", "SmallPanelEndTable",
                "PairedLow", "PairedHigh", "ChainCompactRows", "ChainRepair",
                "Alias29", "RimArithmetic", "Chain", "Small", "High", "Ordinary",
                "Root", "Outside", "ShrincsGolfCandidate", "Trio"):
        if short.startswith(key):
            return key
    return "Other"


def describe(view: dict[str, Source]) -> dict:
    n = sum(s.size for s in view.values())
    digest = hashlib.sha256()
    groups = defaultdict(Counter)
    for m, s in sorted(view.items()):
        digest.update(f"{m}\t{s.digest}\n".encode("utf8"))
        groups[family(m)].update(modules=1, bytes=s.size)
    return {"modules": len(view), "bytes": n, "room": CAP - n,
            "largest": max(s.size for s in view.values()),
            "sha256": digest.hexdigest(), "groups": dict(groups)}


# The first available pair is the default for that revision. These are
# explicit roots only. A different schedule may still be an imported input.
REPAIR = PREFIX + "ChainRepair"
HISTORIES = {
    "fold": ("FoldPlan", "SharedBand"),
    "round": ("GapRoundPlan", "GapRoundQuote"),
    "trim": ("GapTrimPlan", "GapTrimQuote"),
    "cluster": ("GapClusterPlan", "GapClusterQuote"),
    "narrow": ("GapNarrowPlan", "GapNarrowQuote"),
    "clip": ("GapClipPlan", "GapClipQuoted"),
    "load": ("GapLoadPlan", "GapLoadInstalled"),
}
BENCHMARK = re.compile(
    PREFIX + r"(?:ChainRepair(?:OctetPilot\w*|Lane[248]N[0-9]*|"
    r"FactoryTest115B48N(?:8|64)|"
    r"(?:LightTest|Guarded|CapTest|SweepTest|BuildTest|OnlineTest|EmitTest|CertifyTest)"
    r"[0-9]+(?:[A-Za-z]+[0-9]+)*)|SmallPinPeakPilot)"
)


def production_roots(files, history: str | None = None) -> tuple[str | None, list[str], set[str]]:
    choices = {label: {REPAIR + s for s in pair} for label, pair in HISTORIES.items()}
    available = [label for label, roots in choices.items() if roots <= files.keys()]
    options = set().union(*choices.values())
    if history is None:
        history = next(iter(available), None)
    if history is not None and history not in available:
        raise ValueError(f"missing or unknown history alternative {history}")
    if history is None and options.intersection(files):
        raise ValueError("no complete history choice")
    excluded = (options - choices.get(history, set())).intersection(files)
    excluded.update(m for m in files if BENCHMARK.fullmatch(m))
    repair = sorted(m for m in files if m.startswith(REPAIR) and m not in excluded)
    return history, repair, excluded


def history_info(view, history, excluded) -> dict:
    blocked = sorted(n for n in view if BENCHMARK.fullmatch(n))
    if blocked:
        raise ValueError(f"unexpected benchmark in production graph {blocked}")
    return {"choice": history, "excluded_roots": sorted(excluded),
            "required_imports": sorted(excluded.intersection(view))}


def measure() -> dict:
    g = Graph()
    results = {}
    views = {}
    history, repair, excluded = production_roots(g.files)
    published = sorted(m for m in g.files if re.fullmatch(PANEL + r"(?:Prod|Load|EndTable)[\d_]+", m))
    all_pages = S9 + [PANEL + f"Load{q}" for q in range(9, 29)]
    wide = all_pages + WIDER

    def record(label, roots):
        view = g.closure(roots)
        views[label] = describe(view)
        return view

    record("original", S9)
    overlays(g)
    record("overlays", S9)
    record("published", S9 + published)
    results["page_generation"] = add_pages(g)
    record("panel", all_pages)
    record("wide_original_22_27", wide + repair)
    for n, s in emit.data_for(emit.EXTRA).items():
        g.add(Path(n).stem, s)
    emit.duplicate_tables()
    g.add(emit.LOW + "Vector", emit.vector())
    record("panel_vector", all_pages)
    record("with_rim", all_pages + WIDER[:1])
    record("with_pin", all_pages + WIDER[:2])
    record("with_repair", all_pages + WIDER[:2] + repair)
    old = record("with_due", wide + repair)
    if any(emit.LOW + n in old for n in ("Matrix", "Upper")):
        raise ValueError("a retired dependency is still reachable")

    # Model header changes only. The resulting graph is a source diagnostic.
    # No Lean declaration is changed in the checkout or compiled in this step.
    accepted = PREFIX + "ChainRimAccepted"
    previous = g.body(accepted).decode("utf8")
    if previous.count(HEADER) != 1:
        raise ValueError("reproduce the header comparisons on the documented revision")
    g.add(accepted, previous.replace(HEADER, ""))
    record("no_fusion", wide + repair)
    minimal = ["ChainRepairPaid", "ChainRepairReturn"]
    record("no_fusion_paid_return", wide + [PREFIX + m for m in minimal])
    new_header = ("import Uniform2754OrdinaryHistoryProbeOwnerFlat\n"
                  "import Uniform2754OrdinaryHistoryProbePickGuide\n")
    g.add(accepted, new_header + previous[previous.index("namespace "):])
    record("symbolic_no_repair", wide)
    record("symbolic_paid_return", wide + [PREFIX + m for m in minimal])
    record("symbolic_three", wide + [PREFIX + "ChainRepair" + m
                                     for m in ("Join", "SixBook", "VisitsReady")])
    symbolic = record("symbolic", wide + repair)
    results["fallback"] = {m: g.get(m).size for m in sorted(g.fallback)}
    results["views"] = views
    results["repair_roots"] = len(repair)
    results["history"] = history_info(symbolic, history, excluded)
    results["packing"] = packing(g, symbolic)
    return results


# Approximate source-only packing. Keep a separator when removing a block
# comment. Skip ordinary quoted strings, including all encoded data strings.
TOKEN = re.compile(rb'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
DELIMITER = re.compile(rb"/-|-/")
IMPORT_LINE = re.compile(rb"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+([\w.]+)[ \t]*(?:\n|$)")
WORD = re.compile(rb"\b[A-Za-z_]\w{3,}\b")
SCOPE = re.compile(rb"(?m)^[ \t]*namespace[ \t]+([\w.]+)")
REPEATED_SCOPE = re.compile(rb"(?m)^[ \t]*(?:namespace|end|open)[ \t]+[^\n]*")
DECL = re.compile(rb"(?m)^[ \t]*(?:(?:noncomputable|private|protected|partial|unsafe)[ \t]+)*"
                  rb"(?:def|theorem|lemma|structure|inductive|abbrev|class)[ \t]+([\w.]+)")


def stripped(b: bytes) -> bytes:
    if b"--" not in b and b"/-" not in b:
        return b
    out = bytearray()
    start = 0
    while (m := TOKEN.search(b, start)) is not None:
        out += b[start:m.start()]
        start = m.end()
        if m[0].startswith(b'"'):
            out += m[0]
        elif m[0] == b"/-":
            depth = 1
            while depth:
                marker = DELIMITER.search(b, start)
                if marker is None:
                    raise ValueError("unterminated comment in packing model")
                depth += 1 if marker[0] == b"/-" else -1
                start = marker.end()
            out += b" "
    out += b[start:]
    return bytes(out)


def postorder(view: dict[str, Source]) -> list[str]:
    """Keep dependency subtrees near one another, in valid import order."""
    roots = sorted(set(view) - {i for s in view.values() for i in s.imports})
    seen, done, order = set(), set(), []
    pending = [(m, False) for m in reversed(roots)]
    while pending:
        m, after = pending.pop()
        if after:
            if not set(view[m].imports) <= done:
                raise ValueError(f"out of order: {m}")
            order.append(m)
            done.add(m)
        elif m not in seen:
            seen.add(m)
            pending.append((m, True))
            pending.extend((i, False) for i in reversed(view[m].imports))
    if len(order) != len(view):
        raise ValueError("incomplete grouping")
    return order


def bundles(view, order, imports, limit):
    runs, size = [], 0
    for m in order:
        n = view[m].size
        if not runs or len(runs[-1]) == limit or size + n > 7 * 2**20:
            runs.append([])
            size = 0
        runs[-1].append(m)
        size += n
    where = {m: i for i, group in enumerate(runs) for m in group}
    ancestors, libs = [], []
    direct_bytes = reduced_bytes = 0
    for i, group in enumerate(runs):
        parents = {where[d] for m in group for d in view[m].imports} - {i}
        external = {d for m in group for d in imports[m] if d not in where}
        inherited = set().union(*(ancestors[j] for j in parents))
        libraries = set().union(*(libs[j] for j in parents))
        ancestors.append(inherited | parents)
        libs.append(libraries | external)

        def cost(deps, public):
            return sum(len(f"import ShrincsGolfCandidate.G{j}\n") for j in deps) + sum(
                len(f"import {name}\n") for name in public)

        direct_bytes += cost(parents, external)
        reduced_bytes += cost(parents - inherited, external - libraries)
    return {"bundles": len(runs), "direct_headers": direct_bytes,
            "transitive_headers": reduced_bytes}


def packing(g: Graph, view: dict[str, Source]) -> dict:
    counts, scope_counts = Counter(), Counter()
    names, declared = set(), set()
    imports = {}
    comments = headers = 0
    for m in view:
        b = g.body(m)
        clean = stripped(b)
        comments += len(b) - len(clean)
        imports[m] = {s.decode("ascii") for s in IMPORT_LINE.findall(clean)}
        body = IMPORT_LINE.sub(b"", clean)
        headers += len(clean) - len(body)
        for path in SCOPE.findall(body):
            names.update(path.split(b"."))
        for key in DECL.findall(body):
            declared.add(key.split(b".")[-1])
        counts.update(WORD.findall(body))
        for line in REPEATED_SCOPE.findall(body):
            scope_counts.update(WORD.findall(line))

    def estimates(keys, occurrences):
        savings = sorted(((len(k) - 3) * occurrences[k], k) for k in keys
                         if len(k) > 3 and occurrences[k] >= 2)
        return sum(v for v, _ in savings[-2000:])

    total = sum(s.size for s in view.values())
    order = postorder(view)
    scope = estimates(names, scope_counts)
    namespace = estimates(names, counts)
    extended = estimates(names | declared, counts)
    groups = {}
    for limit in (8, 12, 16, 32):
        row = bundles(view, order, imports, limit)
        # Two extra lines per original file allow section/end scoping.
        size = total - comments - headers + row["direct_headers"] + len(view) * len(b"section\nend\n")
        row.update(grouped=size, short_scope=size-scope, short_namespace=size-namespace,
                   short_all=size-extended)
        groups[limit] = row
    return {"comments": comments, "headers": headers, "scope_saving": scope,
            "namespace_saving": namespace, "all_saving": extended, "models": groups}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="include digests, groups and packing diagnostics")
    args = parser.parse_args()
    data = measure()
    if args.json:
        print(json.dumps(data, indent=2, sort_keys=True))
        return
    print(f"{'Source view':<26} {'Modules':>9} {'Bytes':>14} {'Room':>14}")
    for k, v in data["views"].items():
        print(f"{k:<26} {v['modules']:>9,} {v['bytes']:>14,} {v['room']:>14,}")
    print("Additional indexed siblings", sorted(data["fallback"]))
    print("Symbolic groups, largest first")
    groups = data["views"]["symbolic"]["groups"]
    for k, v in sorted(groups.items(), key=lambda kv: -kv[1]["bytes"]):
        print(f"{k:<26} {v['modules']:>9,} {v['bytes']:>14,}")
    print("Packing diagnostics")
    print(json.dumps(data["packing"], indent=2))


if __name__ == "__main__":
    main()
