#!/usr/bin/env python3
"""Plan buildq jobs using changed modules as probe roots."""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import runpy
import subprocess
import os

build = runpy.run_path(str(Path(__file__).with_name("build.py")))
header_imports = build["header_imports"]
EXTERNAL_ROOTS = build["EXTERNAL_ROOTS"]


def git(*args):
    return subprocess.check_output(["git", *args])


def revision(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


def inventory(sha):
    files = {}
    for entry in git("ls-tree", "-rz", sha, "--", "src/").split(b"\0"):
        if entry.endswith(b".lean"):
            meta, path = entry.decode().split("\t", 1)
            files[path[4:-5].replace("/", ".")] = meta.split()[2]
    return files


def graph(files, roots, visit=None):
    deps = {}
    pending = list(sorted(roots))
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        while pending:
            module = pending.pop()
            if module in deps:
                continue
            proc.stdin.write((files[module] + "\n").encode())
            proc.stdin.flush()
            header = proc.stdout.readline().split()
            if len(header) != 3 or header[1] != b"blob":
                raise ValueError(f"missing source for {module}")
            source = proc.stdout.read(int(header[2]))
            if proc.stdout.read(1) != b"\n":
                raise ValueError(f"truncated source for {module}")
            if visit:
                visit(module, source)
            imports = header_imports(source.decode())
            deps[module] = imports
            pending.extend(m for m in imports if m in files and m not in deps)
    if proc.returncode:
        raise ValueError("git cat-file failed")
    return deps


def jobs(deps, changed):
    # Every maximal changed module is mandatory. Their union suffices by
    # transitivity, including paths through unchanged intermediate modules.
    covers = {}
    roots = set(changed)
    for mod in TopologicalSorter(deps).static_order():
        below = set()
        for dep in deps.get(mod, ()):
            below.update(covers[dep])
        if mod in changed:
            roots.difference_update(below)
            below.add(mod)
        covers[mod] = below
    remaining = set(changed)
    while roots:
        job = []
        for _ in range(min(40, len(roots))):
            root = min(roots, key=lambda m: (-len(covers[m] & remaining), m))
            remaining.difference_update(covers[root])
            roots.remove(root)
            job.append(root)
        yield job
    if remaining:
        raise ValueError(f"uncovered changes: {sorted(remaining)}")


def missing_imports(deps, libraries):
    external = {}
    for module in sorted(deps):
        for name in deps[module]:
            if name in deps:
                continue
            if name not in external:
                relative = Path(*name.split(".")).with_suffix(".olean")
                external[name] = any((lib / relative).is_file() for lib in libraries)
            if not external[name]:
                yield module, name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("branch")
    parser.add_argument("base", nargs="?")
    parser.add_argument("--check-imports", action="store_true",
                        help="scan the whole branch instead of planning jobs")
    args = parser.parse_args()
    sha = revision(args.branch)
    files = inventory(sha)
    if args.check_imports:
        if args.base:
            parser.error("--check-imports takes only one revision")
        if git("show", sha + ":lean-toolchain").strip() != Path("lean-toolchain").read_bytes().strip():
            parser.error("run from a checkout with the same pinned Lean toolchain")
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        libraries = [Path(prefix) / "lib/lean"]
        local = {Path(".build").resolve(), Path(".lake/build/lib/lean").resolve()}
        for entry in os.getenv("LEAN_PATH", "").split(os.pathsep):
            if entry and Path(entry).resolve() not in local:
                libraries.append(Path(entry))
        missing = list(missing_imports(graph(files, files), libraries))
        for module, name in missing:
            print(module, name, sep="\t")
        return int(bool(missing))
    if not args.base:
        parser.error("planning requires a base revision")
    old = inventory(revision(args.base))
    changed = {m for m in files if old.get(m) != files[m]}
    for m in sorted(old.keys() - files.keys()):
        print("deleted", m)
    for m in sorted(changed):
        print("changed", m)
    for index, job in enumerate(jobs(graph(files, changed), changed), 1):
        print("job", index, *job)


if __name__ == "__main__":
    raise SystemExit(main())
