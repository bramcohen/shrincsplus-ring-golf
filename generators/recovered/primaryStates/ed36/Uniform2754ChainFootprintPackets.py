"""Rebuild the GatherPool packet trios, preserving the existing kernel checks."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ROOT as INPUT, armor, bits, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintPackets"
HEADER = f"import {HELPER}\n"
PREFIX = "Alias29ContactsPairGatherPool"
SPECS = {}
for shape in range(6):
    for axis in range(7):
        name = f"{PREFIX}{shape}{axis}"
        if shape in (4, 5) and axis == 2:
            SPECS[name + "Front"] = (shape, axis, range(2))
            SPECS[name + "Back"] = (shape, axis, range(2, 5))
        else:
            SPECS[name] = (shape, axis, range(7-axis))
PIN = "ec0989424b0cf349e8ede0e16eeca5cbacfec2795a1e1cf6c4a11935288fa71e"
CASES = ((16, 0), (16, 1), (32, 1), (64, 1), (16, 2), (16, 9))
CALL = re.compile(r'(?m)^s9_packet ([0-5]) ([0-6]) ([0-6]) "([^"]+)"\n')
HEX = re.compile(r"0x[0-9a-f]+")


def originals() -> dict[str, str]:
    data = {n: (INPUT / (n + ".lean")).read_text(encoding="utf8") for n in SPECS}
    digest = sha256()
    for n in sorted(data):
        digest.update((n + "\n" + data[n]).encode("utf8"))
    require(len(data) == 44 and digest.hexdigest() == PIN, "unexpected GatherPool inputs")
    return data


def encode(values: list[int]) -> str:
    require(len(values) == 12, "expected four triples")
    buf = 1
    for v in reversed(values):
        require(0 <= v < 1 << (160*49), "unsupported matrix size")
        length = (v.bit_length()+159)//160
        for j in reversed(range(length)):
            t = (v >> (160*j)) & ((1 << 160)-1)
            if not t:
                buf <<= 1
                continue
            shift = (t & -t).bit_length()-1
            rest = t >> (shift+1)
            width = rest.bit_length()
            require(shift < 64 and width < 128, "unsupported field")
            buf = (((buf << width) | rest) << 14) | (width << 7) | (shift << 1) | 1
        buf = (buf << 6) | length
    return armor(buf)


def decode(text: str) -> list[int]:
    buf = bits(text)
    out = []
    for _ in range(12):
        buf, length = divmod(buf, 64)
        require(length <= 49, "too many lanes")
        v = 0
        for j in range(length):
            buf, nonzero = divmod(buf, 2)
            if not nonzero:
                continue
            buf, shift = divmod(buf, 64)
            buf, width = divmod(buf, 128)
            buf, rest = divmod(buf, 1 << width)
            require(width+shift < 160 and rest.bit_length() == width, "bad lane")
            v |= (2*rest+1) << (160*j+shift)
        require((v.bit_length()+159)//160 == length, "invalid length")
        out.append(v)
    require(buf == 1, "bad packet end marker")
    return out


def block(h: int, e: int, j: int, values: list[int]) -> str:
    require(0 <= h < 6 and min(e, j) >= 0 and e+j <= 6 and len(values) == 12, "bad indices")
    f = f"packet{h}{e}{j}"
    u, b = CASES[h]
    args = f"{u} {b} {e} {j}"
    lines = []
    for k in range(4):
        suffix = f"{k:02b}"
        a, c = ["true" if digit == "1" else "false" for digit in suffix]
        words = " ".join(map(hex, values[3*k:3*k+3]))
        g = f"{f}_{suffix}"
        lines.append(f"def {g} := trio {words}")
        lines.append(f"theorem {g}_ok : agrees {args} {a} {c} {g} := by decide +kernel")
    lines.extend([
        f"def {f} (i o : Bool) := if i then (if o then {f}_11 else {f}_10) else (if o then {f}_01 else {f}_00)",
        f"theorem {f}_ok (i o : Bool) : agrees {args} i o ({f} i o) := by",
        "  cases i <;> cases o",
        *(f"  · exact {f}_{k:02b}_ok" for k in range(4)), "",
    ])
    return "\n".join(lines)


def reconstruct(src: str) -> str:
    require(src.startswith(HEADER), "missing decoder import")
    return CALL.sub(lambda m: block(int(m[1]), int(m[2]), int(m[3]), decode(m[4])), src[len(HEADER):])


COMPARISON = r'''import Uniform2754ChainFootprintPackets

namespace Uniform2754.ChainFootprint.Packets.Audit
open Lean

private partial def same (a b : Syntax) : Bool :=
  match a, b with
  | .atom _ x, .atom _ y => x == y
  | .ident _ _ x _, .ident _ _ y _ => x.eraseMacroScopes == y.eraseMacroScopes
  | .node _ k xs, .node _ j ys =>
    k == j && xs.size == ys.size && (xs.zip ys).all (fun (x,y) => same x y)
  | .missing, .missing => true
  | _, _ => false

macro "s9_compare_packet " h:num e:num l:num s:str " [" refs:command* "]" : command => do
  let built ← Uniform2754.ChainFootprint.Packets.expand h.getNat e.getNat l.getNat s.getString
  let cmds := built.raw.getArgs
  if cmds.size != refs.size then Macro.throwError "different command counts"
  for h : j in [:cmds.size] do
    let some ref := refs[j]? | Macro.throwError "missing original"
    if !same cmds[j] ref.raw then
      Macro.throwError s!"different syntax at {j}\n{repr cmds[j]}\n{repr ref.raw}"
  return ⟨mkNullNode #[]⟩

macro "s9_values% " text:str : term => do
  let some words := unpack text.getString | Macro.throwError "invalid packet"
  let vals := words.map fun n => (⟨(Syntax.mkNumLit (toString n)).raw⟩ : TSyntax `term)
  `([$vals,*])
'''


def overlay(audit: bool = False) -> dict[str, str]:
    data = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")}
    tests = [[] for _ in CASES]
    for name, original in originals().items():
        h, e, rows = SPECS[name]
        vals = [int(m[0], 16) for m in HEX.finditer(original)]
        require(len(vals) == 12 * len(rows), "unexpected literal count")
        out = HEADER + original
        for t, j in enumerate(rows):
            words = vals[12*t:12*t+12]
            ref = block(h, e, j, words)
            require(out.count(ref) == 1, "unexpected packet proof")
            stream = encode(words)
            args = f'{h} {e} {j} "{stream}"'
            out = out.replace(ref, f"s9_packet {args}\n")
            if audit:
                decimal = HEX.sub(lambda m: str(int(m[0], 16)), ref)
                label = f"words{h}{e}{j}"
                tests[h].extend([
                    f"s9_compare_packet {args} [\n{decimal}]",
                    f'theorem {label} : (s9_values% "{stream}" : List Nat) = [{", ".join(map(hex, words))}] := rfl',
                    f"#print axioms {label}",
                ])
        require(reconstruct(out) == original, f"cannot restore {name}")
        if not audit:
            data[name] = out
    if audit:
        for h, rows in enumerate(tests):
            require(len(rows) == 3*28, "missing cases")
            lines = [COMPARISON, "set_option maxHeartbeats 4000000", "set_option maxRecDepth 10000",
                     *rows, "end Uniform2754.ChainFootprint.Packets.Audit", ""]
            data[HELPER + "Audit" + str(h)] = "\n".join(lines)
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="check each command sequence and all twelve literals")
    parser.add_argument("--check", action="store_true", help="also run Lean in the project environment")
    args = parser.parse_args()
    data = overlay(args.audit)
    dest = args.out.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        parser.error("expected a new or empty directory")
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in data.items():
        with (dest / (name + ".lean")).open("xb") as f:
            f.write(text.encode("utf8"))
    actual = {p.stem: p.read_bytes().decode("utf8") for p in dest.glob("*.lean")}
    require(actual == data, "emitted source mismatch")
    if not args.audit:
        require({n: reconstruct(actual[n]) for n in SPECS} == originals(), "source recovery failed")
    print("Emitted", len(data), "files,", sum(len(t.encode()) for t in data.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
