"""Produce a shared literal overlay for Alias29 and verify its exact inverse."""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
PREFIX = "Uniform2754ChainFootprint"
HELPER = PREFIX + "Literals"
ROWS = PREFIX + "Rows"
AUDIT = PREFIX + "RowsAudit"
CACHE = "Alias29CachedRows"
NS = "Alias29.FastRows"
ALPHABET = "".join(chr(i) for i in range(35, 126) if i not in (45, 47, 92))
RANK = {c: i for i, c in enumerate(ALPHABET)}
MASK = (1 << 136) - 1
LITERAL = re.compile(r"\((0x[0-9a-f]+):Int\)")
REF = re.compile(r"\bs9r[0-9]+\b")
HEADER = f"import {ROWS}\n"


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def original(name: str) -> str:
    return (ROOT / f"{name}.lean").read_text(encoding="utf8")


def encode(n: int) -> str:
    require(n > 0, "expected a positive row value")
    groups = []
    while n:
        v, n = n & MASK, n >> 136
        shift = min(3, ((v & -v).bit_length() - 1) // 6) if v else 0
        v >>= 6 * shift
        digits = []
        while v:
            v, d = divmod(v, 88)
            digits.append(ALPHABET[d])
        require(len(digits) <= 21, "row limb exceeds 21 digits")
        groups.append(ALPHABET[len(digits) * 4 + shift] + "".join(reversed(digits)))
    return "".join(reversed(groups))


def decode(s: str) -> int:
    out = j = 0
    while j < len(s):
        h = RANK[s[j]]
        j += 1
        w, t = divmod(h, 4)
        require((w > 0 or h == 0) and j + w <= len(s), "invalid limb header")
        v = 0
        for c in s[j:j+w]:
            v = v * 88 + RANK[c]
            require(v > 0, "unexpected leading zero digit")
        j += w
        x = v << (6*t)
        require(x <= MASK and (out > 0 or x > 0), "invalid limb")
        out = (out << 136) + x
    require(out > 0, "empty row")
    return out


def rows(values: list[str]) -> tuple[str, dict[str, str]]:
    lines = [f"import {HELPER}", f"namespace {NS}", "def s9r0 : Int := 0"]
    names = {"0x0": "s9r0"}
    for v in dict.fromkeys(values):
        if v == "0x0":
            continue
        key = f"s9r{len(names)}"
        packed = encode(int(v, 16))
        require(hex(decode(packed)) == v, f"lossy encoding for {key}")
        lines.append(f'def {key} : Int := s9_int% "{packed}"')
        names[v] = key
    lines.append(f"end {NS}")
    return "\n".join(lines) + "\n", names


def audit(names: dict[str, str]) -> str:
    lines = [HEADER.rstrip(), f"namespace {NS}", "set_option Elab.async false"]
    for v, key in names.items():
        lines.append(f"example : {key} = ({v}:Int) := rfl")
    return "\n".join(lines + [f"end {NS}", ""])


def overlay(with_audit: bool = False) -> dict[str, str]:
    cache = original(CACHE)
    deps = re.findall(r"(?m)^import (Alias29M?Eval[0-9]+)$", cache)
    require(len(deps) == len(set(deps)) == 142, "unexpected proof set")
    values = LITERAL.findall(cache)
    require(len(values) == 978, "unexpected cache size")
    table, names = rows(values)
    reverse = {v: f"({k}:Int)" for k, v in names.items()}
    modules = {HELPER: original(HELPER), ROWS: table}
    counts = Counter()
    for name in [*deps, CACHE]:
        source = original(name)
        require(not REF.search(source), f"name conflict in {name}")
        if name != CACHE:
            require(source.count("by decide +kernel") == 1, f"kernel proof changed in {name}")
            counts.update(LITERAL.findall(source))
        result = HEADER + LITERAL.sub(lambda m: names[m.group(1)], source)
        require("0x" not in result, f"unrecognized integer in {name}")
        restored = REF.sub(lambda m: reverse[m.group(0)], result.removeprefix(HEADER))
        require(restored == source, f"round trip failed for {name}")
        modules[name] = result
    require(counts == Counter(values), "row and proof values differ")
    if with_audit:
        modules[AUDIT] = audit(names)
    return modules


SAMPLE = ("Alias29MEval1100", "Alias29Eval0200", "Alias29Eval4003")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True,
                        help="new or empty directory for isolated overlay source")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true",
                      help="emit just the helper, table and definitional equality checks")
    mode.add_argument("--pilot", action="store_true",
                      help="emit the audit and three production proofs")
    parser.add_argument("--check", action="store_true",
                        help="also compile emitted modules in dependency order")
    args = parser.parse_args()
    folder = args.out.resolve()
    if folder == ROOT or (folder.exists() and (not folder.is_dir() or any(folder.iterdir()))):
        parser.error("--out must be a new or empty directory")
    modules = overlay(args.audit or args.pilot)
    original_bytes = sum(len(original(m).encode("utf8")) for m in modules if m.startswith("Alias29"))
    new_bytes = sum(len(t.encode("utf8")) for m, t in modules.items() if m != AUDIT)
    print("Complete overlay", original_bytes, "to", new_bytes, "bytes,",
          original_bytes - new_bytes, "saved", flush=True)
    if args.audit or args.pilot:
        selection = [HELPER, ROWS, AUDIT, *(SAMPLE if args.pilot else ())]
        modules = {m: modules[m] for m in selection}
    folder.mkdir(parents=True, exist_ok=True)
    for name, txt in modules.items():
        with (folder / f"{name}.lean").open("xb") as file:
            file.write(txt.encode("utf8"))
    print("Emitted", len(modules), "modules", flush=True)
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(folder, modules)


if __name__ == "__main__":
    main()
