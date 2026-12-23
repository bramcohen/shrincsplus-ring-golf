#!/usr/bin/env python3
"""Derive the locally buildable Lean module subset without running Lake.

Reuses header_imports, excluded_tables, all_modules, is_vendored, and src_path
from tools/build.py so both scripts share the exact same Lean header parser.

Flags:
    --all          list all locally buildable modules (sorted, one per line)
    --maximal      list buildable modules not imported by any other buildable module
    --roots        list each import of src/Uniform2754Roots.lean with its status
    --summary      print compact counts of modules, buildable subset, and roots
    --json         with --summary (or alone), format summary output as JSON
    --check-globs  exit non-zero if lakefile.toml globs differ from build.py --lake-globs
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from build import (  # noqa: E402
    ROOT,
    all_modules,
    excluded_tables,
    header_imports,
    is_vendored,
    src_path,
)

EXTERNAL_PREFIXES = ("Lean", "Mathlib", "RiscvZkvm", "Std", "VCVio", "Init")


def _is_external(mod: str) -> bool:
    return mod.split(".", 1)[0] in EXTERNAL_PREFIXES


def build_graph(mods: list[str], excl: set[str]) -> tuple[dict[str, list[str]], dict[str, set[str]], set[str]]:
    """Return (local_deps, blocked_tables, missing_local) for every module in mods."""
    mod_set = set(mods)
    raw_deps: dict[str, list[str]] = {}
    for m in mods:
        text = src_path(m).read_text(encoding="utf-8", errors="replace")
        raw_deps[m] = header_imports(text)

    memo: dict[str, tuple[frozenset[str], bool]] = {}

    def dfs(m: str, stack: set[str]) -> tuple[frozenset[str], bool]:
        if m in memo:
            return memo[m]
        if m in stack:
            return (frozenset(), False)
        stack.add(m)
        tables: set[str] = set()
        missing = False
        for imp in raw_deps.get(m, ()):
            # A locally regenerated table takes precedence over the exclusion list.
            if imp in mod_set:
                sub_t, sub_m = dfs(imp, stack)
                tables.update(sub_t)
                if sub_m:
                    missing = True
            elif imp in excl:
                tables.add(imp)
            elif not _is_external(imp):
                missing = True
        stack.remove(m)
        res = (frozenset(tables), missing)
        memo[m] = res
        return res

    local_deps: dict[str, list[str]] = {}
    blocked: dict[str, set[str]] = {}
    missing_mods: set[str] = set()
    for m in mods:
        local_deps[m] = [imp for imp in raw_deps[m] if imp in mod_set]
        tables, is_missing = dfs(m, set())
        if tables:
            blocked[m] = set(tables)
        if is_missing:
            missing_mods.add(m)
    return local_deps, blocked, missing_mods


def check_globs(mods: list[str]) -> tuple[bool, str]:
    lf = ROOT / "lakefile.toml"
    text = lf.read_text(encoding="utf-8").replace("\r\n", "\n")
    m = re.search(r"^globs = \[\n.*?\n\]\n", text, re.MULTILINE | re.DOTALL)
    if not m:
        return False, "lakefile.toml: could not locate `globs = [...]` block"
    expected = "globs = [\n" + "".join(f'  "{mod}",\n' for mod in mods if not is_vendored(mod)) + "]"
    actual = m.group(0).rstrip("\n")
    if actual == expected:
        count = sum(1 for mod in mods if not is_vendored(mod))
        return True, f"lakefile.toml globs OK ({count} entries)"
    exp_set = set(expected.splitlines()[1:-1])
    act_set = set(actual.splitlines()[1:-1])
    added = sorted(exp_set - act_set)
    removed = sorted(act_set - exp_set)
    parts = ["lakefile.toml globs out of sync with src/:"]
    if added:
        parts.append(f"  missing in lakefile.toml ({len(added)}): {', '.join(added[:10])}")
    if removed:
        parts.append(f"  extra in lakefile.toml ({len(removed)}): {', '.join(removed[:10])}")
    return False, "\n".join(parts)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--all", action="store_true", help="print all buildable modules")
    ap.add_argument("--maximal", action="store_true", help="print maximal buildable modules")
    ap.add_argument("--roots", action="store_true", help="list Uniform2754Roots imports and status")
    ap.add_argument("--summary", action="store_true", help="print compact counts")
    ap.add_argument("--json", action="store_true", help="emit summary as JSON")
    ap.add_argument("--check-globs", action="store_true", help="verify lakefile.toml globs")
    args = ap.parse_args(argv)

    mods = all_modules()
    mod_set = set(mods)
    excl = excluded_tables()
    if args.check_globs and not any((args.all, args.maximal, args.roots, args.summary, args.json)):
        ok, msg = check_globs(mods)
        print(msg)
        return 0 if ok else 1

    local_deps, blocked, missing_mods = build_graph(mods, excl)
    buildable = sorted(m for m in mods if m not in blocked and m not in missing_mods)
    buildable_set = set(buildable)
    imported_by_buildable = {imp for m in buildable for imp in local_deps[m] if imp in buildable_set}
    maximal = sorted(m for m in buildable if m not in imported_by_buildable)

    referenced_tables: set[str] = set()
    for ts in blocked.values():
        referenced_tables.update(ts)

    roots_file = ROOT / "src" / "Uniform2754Roots.lean"
    root_imports = header_imports(roots_file.read_text(encoding="utf-8", errors="replace")) if roots_file.exists() else []
    root_status: list[tuple[str, str]] = []
    n_build = n_blocked = n_absent = 0
    for r in root_imports:
        if r in buildable_set:
            root_status.append((r, "buildable"))
            n_build += 1
        elif r in mod_set:
            root_status.append((r, f"table-blocked ({len(blocked.get(r, set()))} tables)"))
            n_blocked += 1
        else:
            root_status.append((r, "absent"))
            n_absent += 1

    if args.all:
        print("\n".join(buildable))
    if args.maximal:
        print("\n".join(maximal))
    if args.roots:
        for r, st in root_status:
            print(f"{r}: {st}")
    if args.summary or args.json or not any((args.all, args.maximal, args.roots, args.check_globs)):
        data = {
            "total_src_modules": len(mods),
            "buildable_modules": len(buildable),
            "maximal_targets": len(maximal),
            "missing_local_modules": len(missing_mods),
            "excluded_tables_total": len(excl),
            "excluded_tables_referenced": len(referenced_tables),
            "roots_total": len(root_imports),
            "roots_buildable": n_build,
            "roots_table_blocked": n_blocked,
            "roots_absent": n_absent,
        }
        if args.json:
            print(json.dumps(data, indent=2))
        else:
            print(f"Total src/ modules:          {data['total_src_modules']}")
            print(f"Buildable modules:           {data['buildable_modules']}")
            print(f"Maximal buildable targets:   {data['maximal_targets']}")
            print(f"Missing-local modules:       {data['missing_local_modules']}")
            print(f"Excluded tables referenced:  {data['excluded_tables_referenced']} / {data['excluded_tables_total']}")
            print(f"Roots (Uniform2754Roots):    {data['roots_buildable']} buildable, {data['roots_table_blocked']} table-blocked, {data['roots_absent']} absent ({data['roots_total']} total)")

    if args.check_globs:
        ok, msg = check_globs(mods)
        print(msg)
        return 0 if ok else 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
