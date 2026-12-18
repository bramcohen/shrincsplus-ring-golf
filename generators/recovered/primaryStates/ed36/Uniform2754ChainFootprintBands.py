"""Generate exact proofs for the 171 complete spill bands."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ROOT as INPUT, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintBands"
HEADER = "import Uniform2754ChainBinsStack\nimport Uniform2754SmallChunk\n"
NS = "Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch"
SPECS = {f"Uniform2754ChainBinsB{b}N{n}X{x}": (b, n, x)
         for b in (4, 5) for n in range(9) for x in range(14-b)}
DIGEST = "ff4e747b68664b20cc22943b03dc94e720aee61b8934e6be7ba8d42c76925d4c"
CALL = re.compile(re.escape(HEADER) + rf"import {HELPER}\ns9_band ([45]) ([0-8]) ([0-9])\n")


def reference(b: int, n: int, x: int) -> str:
    require(b in (4, 5) and 0 <= n <= 8 and 0 <= x < 14-b, "unsupported spill band")
    stem = f"b{b}n{n}x{x}"
    args = f"16 {2 if b == 4 else 8} {n} {x}"
    commands = [
        f"namespace {NS}",
        "open Uniform2754.Small.Digits.Generator Uniform2754.Small.Digits",
        "set_option maxHeartbeats 220000000",
        "set_option maxRecDepth 38000",
        "set_option exponentiation.threshold 2100000",
    ]
    sums, pages, eqs = [], [], []
    for y in range(14-b):
        row = f"{stem}y{y}"
        for z, span in ((0, 5), (5, 9-b)):
            k = f"{row}z{z}"
            values = f"{args} {y} {z} {span}"
            commands.append(f"def {k} : List ℤ := (eval% hintChunk {values})")
            commands.append(f"theorem {k}Eq : chunk {values} = {k} := by decide +kernel")
        sums.append(f"add {n} {row}z0 {row}z5")
        pages.append(f"page {args} {y}")
        eqs.append(row + "Eq")
        commands.append(f"theorem {eqs[-1]} : {pages[-1]} = {sums[-1]} :=")
        commands.append(f"  pairPage (d:=5) (by decide) {row}z0Eq {row}z5Eq")
    commands.extend([
        f"def {stem} : List ℤ := (eval% stack {n} [{', '.join(sums)}])",
        f"theorem {stem}Eq : band {args} = {stem} := by",
        "  rw [stackBand]",
        f"  change stack {n} [{', '.join(pages)}] = {stem}",
        f"  rw [{', '.join(eqs)}]",
        "  decide +kernel",
        f"#print axioms {stem}Eq",
        f"end {NS}", "",
    ])
    return HEADER + "\n".join(commands)


def originals() -> dict[str, str]:
    data = {}
    digest = sha256()
    for name in sorted(SPECS):
        text = (INPUT / (name + ".lean")).read_text(encoding="utf8")
        require(text == reference(*SPECS[name]), f"different proofs in {name}")
        digest.update((name + "\n" + text).encode("utf8"))
        data[name] = text
    require(len(data) == 171 and digest.hexdigest() == DIGEST, "unexpected band inputs")
    return data


def reconstruct(src: str) -> str:
    m = CALL.fullmatch(src)
    require(m is not None, "unexpected import or band command")
    return reference(*map(int, m.groups()))


COMPARISON = r'''import Uniform2754ChainFootprintBands

namespace Uniform2754.ChainFootprint.Bands.Audit
open Lean

private partial def same (a b : Syntax) : Bool :=
  match a, b with
  | .atom _ x, .atom _ y => x == y
  | .ident _ _ x _, .ident _ _ y _ => x.eraseMacroScopes == y.eraseMacroScopes
  | .node _ k xs, .node _ j ys =>
    k == j && xs.size == ys.size && (xs.zip ys).all (fun (x,y) => same x y)
  | .missing, .missing => true
  | _, _ => false

macro "s9_compare_band " b:num n:num x:num " [" refs:command* "]" : command => do
  let built ← Uniform2754.ChainFootprint.Bands.expand b.getNat n.getNat x.getNat
  let cmds := built.raw.getArgs
  if cmds.size != refs.size then Macro.throwError "different command counts"
  for h : j in [:cmds.size] do
    let some ref := refs[j]? | Macro.throwError "missing original"
    if !same cmds[j] ref.raw then
      Macro.throwError s!"different syntax at {j}\n{repr cmds[j]}\n{repr ref.raw}"
  return ⟨mkNullNode #[]⟩
'''


def overlay(audit: bool = False) -> dict[str, str]:
    inputs = originals()
    helper = (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")
    data = {HELPER: helper}
    if not audit:
        for name, (b, n, x) in SPECS.items():
            out = HEADER + f"import {HELPER}\ns9_band {b} {n} {x}\n"
            require(reconstruct(out) == inputs[name], f"failed to reconstruct {name}")
            data[name] = out
        return data
    for b in (4, 5):
        # The references are syntax data, so the tactic linter has no tactic execution to observe.
        checks = [COMPARISON, "set_option linter.unusedTactic false",
                  "set_option maxHeartbeats 4000000", "set_option maxRecDepth 10000"]
        for name, (k, n, x) in SPECS.items():
            if k == b:
                checks.append(f"s9_compare_band {b} {n} {x} [\n{inputs[name][len(HEADER):]}]")
        checks.extend(["end Uniform2754.ChainFootprint.Bands.Audit", ""])
        data[HELPER + f"Audit{b}"] = "\n".join(checks)
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="compare the parsed command trees")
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
