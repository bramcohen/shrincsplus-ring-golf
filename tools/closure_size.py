#!/usr/bin/env python3
"""Measure the tracked local Lean import closure of a root at a Git revision."""

import argparse
from collections import defaultdict
import subprocess

from build import EXTERNAL_ROOTS, ROOT, header_imports, local_order, src_path


# The venue also permits direct imports from these dependency packages.
DEPENDENCY_ROOTS = (*EXTERNAL_ROOTS, "Batteries", "ToMathlib")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def tracked_sources(commit):
    sources = {}
    for entry in git("ls-tree", "-rz", commit, "--", "src/").split(b"\0"):
        if not entry:
            continue
        metadata, path = entry.split(b"\t", 1)
        mode, _, oid = metadata.split()
        if mode in (b"100644", b"100755") and path.endswith(b".lean"):
            sources[path.decode("utf-8")] = oid
    return sources


def measure(commit, root):
    sources = tracked_sources(commit)
    sizes = {}
    missing = defaultdict(set)
    graph = {}
    pending = [(root, None)]
    with subprocess.Popen(
        ["git", "cat-file", "--batch"], cwd=ROOT,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    ) as blobs:
        while pending:
            module, importer = pending.pop()
            if module in graph:
                continue
            path = src_path(module).relative_to(ROOT).as_posix()
            if path not in sources:
                if importer is None or module.partition(".")[0] not in DEPENDENCY_ROOTS:
                    missing[path].add(importer or "requested root")
                continue

            blobs.stdin.write(sources[path] + b"\n")
            blobs.stdin.flush()
            oid, kind, size_bytes = blobs.stdout.readline().split()
            if oid != sources[path] or kind != b"blob":
                raise ValueError(f"unexpected Git object for {path}")
            size = int(size_bytes)
            source = blobs.stdout.read(size)
            if len(source) != size or blobs.stdout.read(1) != b"\n":
                raise ValueError(f"incomplete Git blob for {path}")
            sizes[path] = size
            imports = header_imports(source.decode("utf-8"))
            graph[module] = [
                name for name in imports
                if src_path(name).relative_to(ROOT).as_posix() in sources
            ]
            pending.extend((name, module) for name in imports)
    if blobs.returncode:
        raise subprocess.CalledProcessError(blobs.returncode, blobs.args)
    local_order(graph, cycle_status=2)
    return sizes, missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="Git commit, branch, or tag")
    parser.add_argument("root", help="Lean module under src/, in dotted notation")
    args = parser.parse_args()
    try:
        commit = git("rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}")
        commit = commit.decode("ascii").strip()
        sizes, missing = measure(commit, args.root)
    except (subprocess.CalledProcessError, ValueError) as exc:
        parser.exit(2, f"closure_size: {exc}\n")

    print(f"Revision: {commit}")
    print(f"Root: {args.root}")
    print(f"Tracked local closure: {sum(sizes.values())} bytes in {len(sizes)} files")
    print("Largest tracked files (bytes):")
    for path, size in sorted(sizes.items(), key=lambda item: (-item[1], item[0]))[:20]:
        print(f"{size:>10}  {path}")
    print(f"Untracked local closure paths at this revision: {len(missing)}")
    for path, importers in sorted(missing.items()):
        print(f"  {path} (from {', '.join(sorted(importers))})")
    if missing:
        print("Incomplete local closure; tracked totals are lower bounds.")
    return 2 if missing else 0


if __name__ == "__main__":
    raise SystemExit(main())
