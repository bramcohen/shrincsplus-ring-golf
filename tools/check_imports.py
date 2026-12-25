"""Inventory every src/ header and reject changes outside the missing-import baseline."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys

from build import EXTERNAL_ROOTS, all_modules, excluded_tables, header_imports, src_path


ALLOWLIST = Path(__file__).with_name("missing_imports.txt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-allowlist", type=Path,
                        help="also reject names added since this version of the allowlist")
    parser.add_argument("--check-exclusions", action="store_true",
                        help="in a clean checkout, reject excluded tables already in src/")
    args = parser.parse_args()

    modules = set(all_modules())
    excluded = excluded_tables()
    imported = set()
    missing = defaultdict(list)
    count = 0
    for module in sorted(modules):
        for name in header_imports(src_path(module).read_text(encoding="utf-8")):
            count += 1
            imported.add(name)
            if name not in modules and name not in excluded and name.split(".")[0] not in EXTERNAL_ROOTS:
                missing[name].append(module)

    files = {m for refs in missing.values() for m in refs}
    print(f"{count} imports in {len(modules)} files")
    print(f"{sum(map(len, missing.values()))} unresolved imports in {len(files)} files "
          f"({len(missing)} distinct names)")
    for name, refs in sorted(missing.items()):
        print(f"{name}: {', '.join(refs)}")
    unused = excluded - imported
    print(f"Unimported exclusions ({len(unused)}):")
    for name in sorted(unused):
        print(name)

    allowed = set(ALLOWLIST.read_text(encoding="utf-8").splitlines())
    errors = {"new unresolved imports": missing.keys() - allowed, "stale": allowed - missing.keys()}
    if args.check_exclusions:
        errors["excluded tables already present in src/"] = modules & excluded
    if args.base_allowlist:
        base = set(args.base_allowlist.read_text(encoding="utf-8").splitlines())
        errors["added to allowlist"] = allowed - base
    for label, names in errors.items():
        if names:
            print(f"{label}: {', '.join(sorted(names))}", file=sys.stderr)
    return int(any(errors.values()))


if __name__ == "__main__":
    sys.exit(main())
