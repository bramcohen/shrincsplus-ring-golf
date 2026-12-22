"""Regenerate the terminal tables for load eight outside the Lean source tree."""
import argparse
import hashlib
import json
from pathlib import Path

from Uniform2754TerminalSeven import DATA, NATIVE, columns, combined


def tables(keys):
    for c in range(3):
        yield NATIVE + f"CombinedQ8C{c}", combined(c, keys, 8)
    for b in (8, 9, 10):
        yield NATIVE + f"PortableQ8P{4*b+3}Columns", columns(b, keys, 8)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.loads((DATA / "Uniform2754TerminalEight.json").read_text())
    files = {m + ".lean": body.encode() for m, body in tables(data)}
    manifest = "".join(f"{hashlib.sha256(files[f]).hexdigest()}  {f}\n" for f in sorted(files))
    if manifest != (DATA / "Uniform2754TerminalEight.sha256").read_text():
        raise ValueError("Terminal modules differ from the SHA-256 manifest")
    args.output.mkdir(parents=True, exist_ok=True)
    for name, body in files.items():
        (args.output / name).write_bytes(body)


if __name__ == "__main__":
    main()
