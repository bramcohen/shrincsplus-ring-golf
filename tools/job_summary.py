#!/usr/bin/env python3
"""Report measured per-module maximum resident set sizes from buildq logs."""
import argparse
from pathlib import Path
import re

GIB = 1 << 30
GNU = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")
HOST = re.compile(r"^\s*(\d+)\s+maximum resident set size", re.M)


def memory(directory):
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    rows = list(memory(args.directory))
    if not rows:
        parser.error("no module logs")
    for name, state, peak in rows:
        if state != "within":
            print(name, state, f"{peak / GIB:.4f} GiB" if peak else "-", sep="\t")
    return int(any(state in {"over", "unknown"} for _, state, _ in rows))


if __name__ == "__main__":
    raise SystemExit(main())
