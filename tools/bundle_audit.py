#!/usr/bin/env python3
"""Read-only source audits for a Lean bundle and its checklist."""
import argparse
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    p = commands.add_parser("pins")
    p.add_argument("checklist", type=Path)
    p.add_argument("bundle", nargs="?", default="origin/bramcohen/bundle-0101e")
    p.set_defaults(run=pins)
    args = parser.parse_args()
    found = False
    for row in args.run(args):
        print(*row, sep="\t")
        found = True
    return int(found)


if __name__ == "__main__":
    raise SystemExit(main())
