#!/usr/bin/env python3
"""Scan Lean source verbatim for build queue rejection patterns."""
import argparse
from pathlib import Path
import re
import sys

REFUSED = re.compile(
    r"sorry|axiom |native_decide|implemented_by|\bextern\b|\binitialize\b|"
    r"elab |macro|syntax|run_cmd|#eval|IO\.|unsafe")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", help="module names or Lean paths, default stdin")
    args = parser.parse_args()
    modules = args.modules or sys.stdin.read().split()
    if not modules:
        parser.error("no modules supplied")
    failed = False
    for module in modules:
        path = Path(module) if module.endswith(".lean") else Path("src", *module.split(".")).with_suffix(".lean")
        try:
            with path.open(encoding="utf-8") as source:
                for number, line in enumerate(source, 1):
                    for hit in REFUSED.finditer(line):
                        print(f"{path}:{number}:{hit.start()+1}: {hit[0]}")
                        failed = True
        except OSError as exc:
            print(f"{path}: {exc}", file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
