#!/usr/bin/env python3
"""Scan the tracked src/ import closure at a Git revision without building it.

Package imports are reported at the boundary. Missing repository imports make
the scan incomplete, including generated tables absent from the revision.
Optionally write a standalone Lean axiom report for use with that revision's
compiled modules. Exit 0 for a clean scan, 1 for hits, or 2 for an incomplete
scan or an error. Hits include tokens in comments and strings.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys

from build import EXTERNAL_ROOTS, ROOT, header_imports


FORBIDDEN = re.compile(
    r"@\[\s*extern\b|\b(?:sorry|sorryAx|admit|native_decide|bv_decide|"
    r"implemented_by|unsafe|axiom|elab(?:_rules)?|macro(?:_rules)?|syntax|declare_syntax_cat)\b"
)
LEAN_NAME = re.compile(r"[\w][\w'!?]*(?:\.[\w][\w'!?]*)*")


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def tracked_modules(commit):
    tree = git("ls-tree", "-r", "-z", commit, "--", "src")
    modules = {}
    for entry in tree.split(b"\0"):
        if not entry:
            continue
        info, path = entry.decode("utf-8").split("\t", 1)
        mode, kind, object_id = info.split()
        if kind == "blob" and mode.startswith("100") and path.endswith(".lean"):
            module = path[len("src/"):-len(".lean")].replace("/", ".")
            modules[module] = (path, object_id)
    return modules


def read_blob(process, object_id):
    process.stdin.write(f"{object_id}\n".encode("ascii"))
    process.stdin.flush()
    response = process.stdout.readline().split()
    if len(response) != 3 or response[1] != b"blob":
        raise ValueError(f"could not read blob {object_id} from Git")
    size = int(response[2])
    content = process.stdout.read(size)
    if len(content) != size or process.stdout.read(1) != b"\n":
        raise ValueError(f"short read for blob {object_id}")
    return content.decode("utf-8")


def scan_text(path, source):
    line = 1
    previous_offset = 0
    hits = 0
    for match in FORBIDDEN.finditer(source):
        offset = match.start()
        line += source.count("\n", previous_offset, offset)
        column = offset - source.rfind("\n", 0, offset)
        token = "@[extern" if match[0].startswith("@[") else match[0]
        print(f"{path}:{line}:{column}: {token}")
        previous_offset = offset
        hits += 1
    return hits


def scan_closure(commit, roots):
    modules = tracked_modules(commit)
    missing_roots = set(roots) - modules.keys()
    if missing_roots:
        raise ValueError(f"roots absent from tracked src/: {', '.join(sorted(missing_roots))}")

    pending = list(reversed(roots))
    seen = set()
    external = set()
    missing = defaultdict(set)
    hits = 0
    with subprocess.Popen(
        ["git", "-C", str(ROOT), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    ) as process:
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            seen.add(module)
            path, object_id = modules[module]
            source = read_blob(process, object_id)
            hits += scan_text(path, source)
            for dependency in reversed(header_imports(source)):
                if dependency in modules:
                    pending.append(dependency)
                elif dependency.partition(".")[0] in EXTERNAL_ROOTS:
                    external.add(dependency)
                else:
                    missing[dependency].add(module)
        process.stdin.close()
        if process.wait():
            raise ValueError("git cat-file failed")

    print(f"{commit}: {len(seen)} tracked closure files scanned, {hits} token hits", file=sys.stderr)
    if external:
        print(f"External imports outside the source scan ({len(external)}):", file=sys.stderr)
        for dependency in sorted(external):
            print(f"  {dependency}", file=sys.stderr)
    if missing:
        print(f"Incomplete scan: {len(missing)} unresolved local imports:", file=sys.stderr)
        for dependency, importers in sorted(missing.items()):
            print(f"  {dependency}: {', '.join(sorted(importers))}", file=sys.stderr)
    return 2 if missing else int(hits > 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("roots", nargs="+", metavar="ROOT", help="tracked Lean module(s) under src/")
    parser.add_argument("--emit-lean", type=Path, metavar="FILE")
    parser.add_argument("--theorem", action="append", default=[], metavar="NAME",
                        help="fully qualified theorem to print (repeatable)")
    args = parser.parse_args()
    if bool(args.emit_lean) != bool(args.theorem):
        parser.error("--emit-lean and at least one --theorem must be given together")
    if invalid := [name for name in args.roots + args.theorem if not LEAN_NAME.fullmatch(name)]:
        parser.error(f"invalid Lean name: {invalid[0]!r}")

    try:
        commit = git("rev-parse", "--verify", "--end-of-options", f"{args.revision}^{{commit}}").decode().strip()
        result = scan_closure(commit, args.roots)
        if args.emit_lean:
            imports = [f"import {root}" for root in dict.fromkeys(args.roots)]
            queries = [f"#print axioms {name}" for name in args.theorem]
            args.emit_lean.write_text("\n".join(imports + [""] + queries) + "\n", encoding="utf-8")
        return result
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"check_axiom_closure: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
