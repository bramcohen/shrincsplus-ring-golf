"""Generate S9 histogram slot overlays and compare Lean expansion with each source."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
GRID = "Uniform2754ChainFootprintGrid"
HELPER = "Uniform2754ChainFootprintHist"
PREFIX = "Uniform2754ChainRimHistU"
NAME = re.compile(PREFIX + r"(\d+)B(\d+)N(\d+)(?:At(\d+))?")
BLOCK = re.compile(r"(?ms)^namespace Slot(\d+)\n.*?^end Slot\1\n")
IMPORT = f"import {HELPER}\n"


def helpers() -> dict[str, str]:
    return {name: (ROOT / f"{name}.lean").read_text(encoding="utf8") for name in (GRID, HELPER)}


def audit_source(slots: dict[tuple[int, ...], str]) -> str:
    # Execute the pure expansion in Lean, checking the complete text including
    # the original hexadecimal constants, proof bodies and namespace boundaries.
    lines = [IMPORT.rstrip(), "open Uniform2754.ChainFootprint.Hist",
             "set_option maxHeartbeats 14000000", "set_option maxRecDepth 16000",
             "private def compareSlot (u b n m : Nat) (expected : String) : IO Unit := do",
             '  let actual := String.intercalate "\\n" (commands u b n m).toList',
             "  unless actual == expected do",
             '    throw (IO.userError s!"mismatch in slot {u} {b} {n} {m}")']
    for key, text in sorted(slots.items()):
        args = " ".join(map(str, key))
        expected = json.dumps(text.removesuffix("\n"), ensure_ascii=False)
        lines.append(f"#eval compareSlot {args} {expected}")
    return "\n".join(lines) + "\n"


def transform(source: Path = ROOT, selected=()) -> tuple[dict, dict]:
    modules = {}
    slots = {}
    names = {p.stem: p for p in source.glob(f"{PREFIX}*.lean") if NAME.fullmatch(p.stem)}
    if not names or set(selected) - names.keys():
        raise ValueError("missing histogram inputs")
    # Build per-slot files first, then any modules joining them.
    for name in sorted(set(selected) or names, key=lambda s: ("At" not in s, s)):
        u, b, n = map(int, NAME.fullmatch(name).groups()[:3])
        text = names[name].read_text(encoding="utf8")
        if f"\nnamespace HistU{u}B{b}N{n}\n" not in text:
            raise ValueError(f"unexpected namespace in {name}")
        seen = []

        def replace(match: re.Match) -> str:
            m = int(match[1])
            key = (u, b, n, m)
            if key in slots or u not in (16, 32, 64) or b > 10 or n > 2 or m >= 16:
                raise ValueError(f"unexpected slot {key}")
            block = match[0]
            if f"bucket.Good {u} {b} {n} {m} " not in block:
                raise ValueError(f"unexpected slot endpoint {key}")
            slots[key] = block
            seen.append(key)
            return f"s9_hist_slot {u} {b} {n} {m}\n"

        body = BLOCK.sub(replace, text)
        if "namespace Slot" in body or "end Slot" in body:
            raise ValueError(f"unmatched slot delimiters in {name}")
        if seen:
            restored = body
            for key in seen:
                args = " ".join(map(str, key))
                restored = restored.replace(f"s9_hist_slot {args}\n", slots[key])
            if restored != text:
                raise ValueError(f"round trip failed for {name}")
            modules[name] = IMPORT + body
        else:
            if "def catalogue" not in text:
                raise ValueError(f"unexpected join {name}")
            modules[name] = text
    if not slots:
        raise ValueError("no slot bodies selected")
    return modules, slots


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT, help="directory of HistU modules")
    parser.add_argument("--module", action="append", help="full module name to emit (repeatable)")
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--audit", action="store_true", help="emit independent expansion comparisons")
    parser.add_argument("--check", action="store_true", help="also compile emitted modules")
    args = parser.parse_args()
    folder = args.out.resolve()
    if folder in (ROOT, args.source.resolve()) or (folder.exists() and
            (not folder.is_dir() or any(folder.iterdir()))):
        parser.error("--out must be a new or empty directory")
    modules, slots = transform(args.source, args.module or ())
    leaves = sum(s.count("by decide +kernel") for s in slots.values())
    files = helpers()
    if args.audit:
        files[HELPER + "Audit"] = audit_source(slots)
    else:
        files.update(modules)
    folder.mkdir(parents=True, exist_ok=True)
    for name, txt in files.items():
        with (folder / f"{name}.lean").open("xb") as file:
            file.write(txt.encode("utf8"))
    print(len(slots), "slots,", leaves, "kernel checks,", len(files), "emitted modules,",
          sum(len(t.encode("utf8")) for t in files.values()), "bytes", flush=True)
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(folder, files)


if __name__ == "__main__":
    main()
