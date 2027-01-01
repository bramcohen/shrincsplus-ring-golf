#!/usr/bin/env python3
"""Read-only source audits for a Lean bundle and its checklist."""
import argparse
from collections import defaultdict
import hashlib
import re
from pathlib import Path
import runpy
import subprocess
import tomllib

plan = runpy.run_path(str(Path(__file__).with_name("probe_plan.py")))
git, revision, inventory = (plan[k] for k in ("git", "revision", "inventory"))


def pins(args):
    tip = revision(args.bundle)
    files = inventory(tip)
    for leaf in tomllib.loads(args.checklist.read_text())["leaf"]:
        sha, module = leaf["sha"], leaf["module"]
        if not sha:
            continue
        path = "src/" + module.replace(".", "/") + ".lean"
        try:
            listing = git("ls-tree", revision(sha), "--", path).split()
        except subprocess.CalledProcessError:
            yield leaf["id"], module, sha, "revision unavailable"
            continue
        old = listing[2].decode() if listing else None
        if not old or old != files.get(module):
            yield leaf["id"], module, sha, old or "absent", files.get(module, "absent")


def lean_files(ref):
    files = {}
    for entry in git("ls-tree", "-rz", revision(ref)).split(b"\0"):
        if entry.endswith(b".lean"):
            meta, path = entry.decode().split("\t", 1)
            files[path] = meta.split()[2]
    return files


def provenance(args):
    bundle, base = lean_files(args.bundle), lean_files(args.base)
    pending = {p for p in bundle.keys() | base.keys() if bundle.get(p) != base.get(p)}
    for tip in args.owners:
        owner = lean_files(tip)
        pending = {p for p in pending if owner.get(p) != bundle.get(p)}
    for path in sorted(pending):
        yield path, bundle.get(path, "deleted")


def reachable(edges, key):
    seen = set()
    pending = list(edges[key])
    while pending:
        item = pending.pop()
        if item not in seen:
            seen.add(item)
            pending.extend(edges.get(item, ()))
    return seen


def dag(args):
    data = tomllib.loads(args.checklist.read_text())
    leaves = {x["id"]: set(x["premises"]) for x in data["leaf"]}
    groups = {x["id"]: set(x["children"]) for x in data["group"]}
    for edges, valid in [(leaves, leaves.keys()), (groups, groups.keys() | leaves.keys())]:
        for key, children in edges.items():
            for missing in sorted(children - valid):
                yield key, "missing", missing
            if key in reachable(edges, key):
                yield key, "cycle"
    for group, children in groups.items():
        descendants = reachable(groups, group) & leaves.keys()
        if not descendants:
            yield group, "empty"
        for asm in sorted(children & leaves.keys()):
            if asm.endswith(".ASM"):
                missing = descendants - {asm} - reachable(leaves, asm)
                if missing:
                    yield asm, "uncovered", *sorted(missing)


def lake_issues(config, modules):
    exact, prefixes = set(), set()
    for lib in config["lean_lib"]:
        if lib.get("srcDir", config.get("srcDir", ".")) != "src":
            continue
        roots = set(lib.get("roots", [lib["name"]]))
        for name in sorted(roots - modules):
            yield "missing root", name
        exact.update(roots)
        for glob in lib.get("globs", [r + ".*" for r in roots]):
            if glob.endswith((".*", ".+")):
                prefixes.add(glob[:-1])
                if glob.endswith(".*"):
                    exact.add(glob[:-2])
            else:
                exact.add(glob)
                if glob not in modules and glob not in roots:
                    yield "missing glob", glob
    for module in sorted(modules - exact):
        if not module.startswith(tuple(prefixes)):
            yield "uncovered", module


def lake(args):
    sha = revision(args.bundle)
    config = tomllib.loads(git("show", sha + ":lakefile.toml").decode())
    yield from lake_issues(config, set(inventory(sha)))


def duplicates(args):
    files = inventory(revision(args.bundle))
    absent = set(args.roots) - files.keys()
    if absent:
        raise ValueError(f"missing roots {sorted(absent)}")
    strip = runpy.run_path(str(Path(__file__).with_name("leaf_report.py")))["strip_comments"]
    groups = defaultdict(list)

    def visit(module, data):
        code = strip(data.decode(), keep_strings=True)
        compact = re.sub(r'"(?:[^"\\]|\\.)*"|\s+', lambda m: "" if m[0].isspace() else m[0], code)
        groups[hashlib.sha256(compact.encode()).digest()].append((module, len(data)))

    deps = plan["graph"](files, args.roots, visit)
    for mod, imports in sorted(deps.items()):
        for name in imports:
            if name not in files and name.split(".")[0] not in plan["EXTERNAL_ROOTS"]:
                yield "incomplete", mod, name
    for members in groups.values():
        if len(members) > 1:
            kind = "identical" if len({files[m] for m, _ in members}) == 1 else "normalized"
            yield kind, sum(n for _, n in members), *(f"{m}={n}" for m, n in sorted(members))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    p = commands.add_parser("pins")
    p.add_argument("checklist", type=Path)
    p.add_argument("bundle", nargs="?", default="origin/bramcohen/bundle-0101e")
    p.set_defaults(run=pins)
    p = commands.add_parser("provenance")
    p.add_argument("bundle")
    p.add_argument("base")
    p.add_argument("owners", nargs="+")
    p.set_defaults(run=provenance)
    p = commands.add_parser("dag")
    p.add_argument("checklist", type=Path)
    p.set_defaults(run=dag)
    p = commands.add_parser("lake")
    p.add_argument("bundle", nargs="?", default="HEAD")
    p.set_defaults(run=lake)
    p = commands.add_parser("duplicates")
    p.add_argument("bundle")
    p.add_argument("roots", nargs="+")
    p.set_defaults(run=duplicates)
    args = parser.parse_args()
    found = False
    for row in args.run(args):
        print(*row, sep="\t")
        found = True
    return int(found)


if __name__ == "__main__":
    raise SystemExit(main())
