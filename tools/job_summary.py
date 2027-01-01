#!/usr/bin/env python3
"""Report measured per-module maximum resident set sizes from buildq logs."""
import argparse
import runpy
import subprocess
import sys
from pathlib import Path
import re

check_tree = runpy.run_path(str(Path(__file__).with_name("leaf_report.py")))["check_tree"]
GIB = 1 << 30
GNU = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")
HOST = re.compile(r"^\s*(\d+)\s+maximum resident set size", re.M)


def memory(directory):
    check_tree(directory)
    for path in sorted(directory.glob("*.log")):
        text = path.read_text(errors="replace")
        values = [int(v) * 1024 for v in GNU.findall(text)]
        values.extend(map(int, HOST.findall(text)))
        if not values:
            yield path.stem, "unknown", None
            continue
        peak = max(values)
        state = "over" if peak > 11 * GIB else "watch" if peak > 8 * GIB else "within"
        yield path.stem, state, peak


def summary(args, rows):
    directory = args.directory.resolve()
    output = args.summary.resolve()
    if (args.summary.is_symlink() or output.is_relative_to(directory)
            or (args.artifacts and output.is_relative_to(args.artifacts.resolve()))):
        raise ValueError("write the summary outside the job tree")
    artifacts = args.artifacts or directory
    tool = Path(__file__).with_name("leaf_report.py")
    child = subprocess.run([sys.executable, "-I", "-B", str(tool), str(args.checklist),
                            str(artifacts), "--timings", str(directory),
                            *(f"--library={p}" for p in getattr(args, "library", ()))],
                           text=True, stdout=subprocess.PIPE)
    if child.returncode not in (0, 1) or not child.stdout.strip():
        raise ValueError("leaf report failed to produce evidence")
    lines = ["# Build report", "", "## Checklist leaves", "",
             "Measured Lean process times repeat for leaves sharing a module. A dash means unknown.",
             "", "| Leaf | Status | Module | Name | Evidence | Checklist SHA | CPU s | Wall s |",
             "|---|---|---|---|---|---|---:|---:|"]
    for row in child.stdout.splitlines():
        fields = row.replace("|", "&#124;").split("\t")
        if len(fields) != 8:
            raise ValueError("unexpected leaf report format")
        lines.append("| " + " | ".join(fields) + " |")
    lines.extend(["", "## Measured peak RSS by module", "",
                  "These individual process peaks do not establish aggregate memory use.",
                  "", "| Module | Status | GiB |", "|---|---|---:|"])
    for name, state, peak in rows:
        size = "-" if peak is None else f"{peak/GIB:.4f}"
        lines.append(f"| {name} | {state} | {size} |")
    output.write_text("\n".join(lines) + "\n")
    return child.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--summary", nargs="?", const=Path("summary.md"), type=Path)
    parser.add_argument("--artifacts", type=Path, help="separate olean root")
    parser.add_argument("--checklist", type=Path, default=Path("docs/lean/checklist.toml"))
    parser.add_argument("--library", type=Path, action="append", default=[])
    args = parser.parse_args()
    rows = list(memory(args.directory))
    if not rows:
        parser.error("no module logs")
    if args.summary:
        if summary(args, rows):
            return 1
    for name, state, peak in rows:
        if state != "within":
            print(name, state, f"{peak / GIB:.4f} GiB" if peak else "-", sep="\t")
    return int(any(state in {"over", "unknown"} for _, state, _ in rows))


if __name__ == "__main__":
    raise SystemExit(main())
