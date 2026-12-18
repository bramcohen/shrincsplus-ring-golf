"""Emit ordinary, striped and terminal S9 proof templates without editing inputs."""
from __future__ import annotations

import argparse
from pathlib import Path
import os
import re
import subprocess
import sys

import uniform2754_join_pages as joins
import uniform2754_panel_production as production
import uniform2754_panel_terminal as terminal

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintPages"
DUMP = HELPER + "Dump"
LOADS = range(9, 29)
ALL = tuple((q, u, b) for q in LOADS for u, b in joins.pages(q))
FULL = "Uniform2754ChainCompactFullDaily"
BOOK = "Uniform2754SmallPanelBook"
END = "Uniform2754SmallPanelFinalBand"
END_TABLE = "Uniform2754SmallPanelEndTable"


def original(q: int, u: int, b: int) -> tuple[str, str]:
    if (q, u, b) not in ALL:
        raise ValueError(f"invalid page {(q, u, b)}")
    return terminal.terminal(q) if b == 10 else production.body(q, u, b)


def normalize(s: str) -> str:
    # Preserve all arithmetic limits. Omit instrumentation and standardize
    # the eleven earlier files that predate this scheduling option.
    s = s.replace("set_option profiler true\n", "")
    if "set_option Elab.async false\n" not in s:
        s = s.replace("set_option exponentiation.threshold 240000\n",
                      "set_option exponentiation.threshold 240000\nset_option Elab.async false\n")
    return s


def reference(q: int, u: int, b: int) -> tuple[str, str, str]:
    name, src = original(q, u, b)
    p = ROOT / (name + ".lean")
    if p.is_file() and normalize(p.read_text(encoding="utf8")) != normalize(src):
        raise ValueError(f"generator no longer matches {p.name}")
    head, body = normalize(src).split("namespace ", 1)
    required = [END_TABLE + str(q), END] if b == 10 else [FULL, BOOK]
    if head != "".join(f"import {m}\n" for m in required):
        raise ValueError(f"unexpected dependencies in {name}")
    return name, head, "namespace " + body


def page(q: int, u: int, b: int) -> tuple[str, str]:
    name, imports, _ = reference(q, u, b)
    return name, f"import {HELPER}\n{imports}s9_panel {q} {u} {b}\n"


def grouped(q: int) -> tuple[str, str]:
    """Keep the load theorem body. Put its 21 subproofs in the same module."""
    name = f"Uniform2754SmallPanelLoad{q}"
    source = joins.source(q)
    current = ROOT / (name + ".lean")
    if current.is_file() and current.read_text(encoding="utf8") != source:
        raise ValueError(f"join changed for {name}")
    headers = "".join(f"import {dep}\n" for dep in (HELPER, FULL, BOOK, END_TABLE + str(q), END))
    original_imports = ""
    cmds = ""
    for u, b in joins.pages(q):
        original_imports += "import " + reference(q, u, b)[0] + "\n"
        cmds += f"s9_panel {q} {u} {b}\n"
    if not source.startswith(original_imports):
        raise ValueError(f"invalid join imports for {name}")
    return name, headers + cmds + source[len(original_imports):]


def audit_source() -> str:
    # This test-only module prints the expansion. No IO is used by the template.
    return f"""import {HELPER}
open Uniform2754.ChainFootprint

#eval show IO Unit from do
  for q in [9:29] do
    for u in [16, 32, 64] do
      for b in [:11] do
        if valid q u b then
          IO.println s!"BEGIN {{q}} {{u}} {{b}}"
          IO.println (String.intercalate "\\n" (commands q u b).toList)
  IO.println "END"
"""


def compare(dump: str) -> tuple[int, int]:
    """Check the full set of keys, order, exact text and declaration counts."""
    lines = []
    proofs = 0
    leaves = 0
    for q, u, b in ALL:
        body = reference(q, u, b)[2]
        lines.append(f"BEGIN {q} {u} {b}\n{body}")
        proofs += body.count("theorem ")
        leaves += body.count("by decide +kernel")
    expect = "".join(lines) + "END"
    if dump.strip() != expect:
        a, b = dump.strip().splitlines(), expect.splitlines()
        i = next((j for j, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"expansion mismatch at line {i+1}: {a[i:i+1]} vs {b[i:i+1]}")
    return proofs, leaves


def measure() -> dict[str, int]:
    data = {"pages": 0, "joins": 0, "separate": 0, "grouped": 0, "published": 0}
    for q, u, b in ALL:
        m, text = original(q, u, b)
        file = ROOT / (m + ".lean")
        if file.is_file():
            data["published"] += 1
            text = file.read_text(encoding="utf8")
        data["pages"] += len(text.encode("utf8"))
        data["separate"] += len(page(q, u, b)[1].encode("utf8"))
    for q in LOADS:
        data["joins"] += len(joins.source(q).encode("utf8"))
        data["grouped"] += len(grouped(q)[1].encode("utf8"))
    helper = (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")
    data["helper"] = len(helper.encode("utf8"))
    data["separate"] += data["helper"]
    data["grouped"] += data["helper"]
    return data


_COLOR = re.compile(rb"\x1b\[[0-9;]*[a-zA-Z]")
_CRASH = re.compile(
    rb"(?im)(?:^\s*(?:PANIC\b(?![!])|\[PANIC\])|\bPANIC\s+at\b|\bpanicked at\b|"
    rb"\b(?:assertion (?:violation|failed)|segmentation fault|stack overflow|"
    rb"fatal error:|internal compiler error|uncaught exception:|SIGSEGV\b|SIGABRT\b))")


def check_result(name: str, res: subprocess.CompletedProcess) -> None:
    """Lean may print an internal panic even when the process returns zero."""
    if res.stderr:
        sys.stderr.buffer.write(res.stderr)
    if name != DUMP and res.stdout:
        sys.stdout.buffer.write(res.stdout)
    if name == DUMP and res.returncode:
        sys.stderr.buffer.write(res.stdout[:4000])
    res.check_returncode()
    for stream in (res.stderr, res.stdout):
        for line in stream.splitlines():
            if _CRASH.search(_COLOR.sub(b"", line)):
                raise RuntimeError(f"compiler diagnostic in {name}: {line[:240]!r}")


def verify(folder: Path, modules: dict[str, str]) -> None:
    if sys.platform not in ("linux", "darwin"):
        raise SystemExit("Use the project Linux or macOS Lean environment for replay")
    lib = folder / "lib"
    lib.mkdir()
    tool = ROOT.parent / "leanmetrics" / "bin" / "lean"
    env = os.environ.copy()
    paths = [str(lib), str(ROOT.parents[3] / ".build")]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    env["LEAN_METRICS_LOG"] = str(folder / "runs.jsonl")
    threads = int(env.get("UNIFORM_LEAN_THREADS", "4"))
    if threads <= 0:
        raise ValueError("invalid worker thread count")
    for name in modules:
        print("Checking", name, flush=True)
        res = subprocess.run([str(tool), "-j", str(threads), "-DautoImplicit=false",
                              "-R", str(folder), "-o", str(lib / (name + ".olean")),
                              str(folder / (name + ".lean"))],
                             env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        check_result(name, res)
        if name == DUMP:
            expansion = res.stdout.decode("utf8")
            (folder / "expansion.txt").write_bytes(res.stdout)
            proofs, leaves = compare(expansion)
            print(len(ALL), "pages,", proofs, "theorems,", leaves, "kernel leaves verified as text")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true",
                      help="print all expansions with Lean and compare them to the original proof text")
    mode.add_argument("--page", nargs=3, type=int, metavar=("Q", "U", "B"), action="append",
                      help="emit a single page (repeatable)")
    mode.add_argument("--grouped", action="store_true",
                      help="group all pages by load and keep each load theorem body")
    parser.add_argument("--load", type=int, choices=LOADS, action="append",
                        help="restrict separate or grouped output to one or more loads")
    parser.add_argument("--check", action="store_true", help="also compile generated source")
    args = parser.parse_args()
    if args.load and (args.audit or args.page):
        parser.error("--load requires separate or grouped output")
    dest = args.out.resolve()
    if dest == ROOT or (dest.exists() and (not dest.is_dir() or any(dest.iterdir()))):
        parser.error("--out must be a new or empty directory")
    src = (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")
    modules = {HELPER: src}
    loads = sorted(set(args.load or LOADS))
    if args.audit:
        modules[DUMP] = audit_source()
    elif args.grouped:
        modules.update(grouped(q) for q in loads)
    elif args.page:
        modules.update(page(*key) for key in args.page)
    else:
        modules.update(page(q, u, b) for q in loads for u, b in joins.pages(q))
    print("Complete-family byte counts", measure(), flush=True)
    dest.mkdir(parents=True, exist_ok=True)
    for name, body in modules.items():
        with (dest / (name + ".lean")).open("xb") as f:
            f.write(body.encode("utf8"))
    print("Emitted", len(modules), "modules,", sum(len(s.encode("utf8")) for s in modules.values()),
          "bytes", flush=True)
    if args.audit or args.check:
        verify(dest, modules)


if __name__ == "__main__":
    main()
