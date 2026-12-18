"""Share complete Tree.test proof families while keeping the individual kernel checks."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ROOT as INPUT, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintBranches"
HEADER = f"import {HELPER}\n"
NAMES = (
    "Alias29Check06I",
    *(f"Alias29Check{i:02}{s}" for i in range(7, 29) for s in "BCDEF"),
    *(f"Uniform2754Load{i}Stage{j}" for i in range(15, 22) for j in range(1, 10)),
)
DIGEST = "5a2173fb13ec8fedbd4411388a575fb84c0e206cb73c862d0e36b9b8357beb5f"
FIRST = re.compile(r"(?m)^theorem q([1-9])(L{1,6}) : Tree.test [^\n]* := by decide \+kernel$")
CALL = re.compile(r"(?m)^s9_tree ([1-9]) ([1-6])\n")


def originals() -> dict[str, str]:
    data = {n: (INPUT / (n + ".lean")).read_text(encoding="utf8") for n in NAMES}
    digest = sha256()
    for n in sorted(data):
        digest.update((n + "\n" + data[n]).encode("utf8"))
    require(len(data) == 174 and digest.hexdigest() == DIGEST, "unexpected tree proof sources")
    return data


def block(i: int, depth: int) -> str:
    require(1 <= i <= 9 and 1 <= depth <= 6, "invalid tree")

    def node(s: str) -> str:
        t = f"t{i}" + "".join(".left" if c == "L" else ".right" for c in s)
        q = f"q{i}{s}"
        head = f"theorem {q} : Tree.test a{i} {t} = true := "
        if len(s) == depth:
            return head + "by decide +kernel\n"
        children = node(s + "L") + node(s + "R")
        return children + head + f"Tree.join _ {t} {q}L {q}R\n"

    return node("")


def reconstruct(text: str) -> str:
    require(text.startswith(HEADER), "missing tree import")
    return CALL.sub(lambda m: block(int(m[1]), int(m[2])), text[len(HEADER):])


def pack(src: str) -> str:
    found = FIRST.findall(src)
    require(found and len({i for i, _ in found}) == len(found), "unexpected leftmost leaves")
    roots = re.findall(r"(?m)^theorem q([1-9]) : Tree.test [^\n]* := Tree.join ", src)
    require([i for i, _ in found] == roots, "unmatched tree root or leaf")
    text = src
    for idx, left in found:
        original = block(int(idx), len(left))
        require(text.count(original) == 1, "different names, statements or proofs")
        text = text.replace(original, f"s9_tree {idx} {len(left)}\n")
    text = HEADER + text
    require(reconstruct(text) == src, "failed to restore original tree")
    return text


COMPARISON = r'''import Uniform2754ChainFootprintBranches

namespace Uniform2754.ChainFootprint.Branches.Audit
open Lean

private partial def same (a b : Syntax) : Bool :=
  match a, b with
  | .atom _ x, .atom _ y => x == y
  | .ident _ _ x _, .ident _ _ y _ => x.eraseMacroScopes == y.eraseMacroScopes
  | .node _ k xs, .node _ j ys =>
    k == j && xs.size == ys.size && (xs.zip ys).all (fun (x,y) => same x y)
  | .missing, .missing => true
  | _, _ => false

macro "s9_compare " i:num d:num " [" refs:command* "]" : command => do
  let built ← Uniform2754.ChainFootprint.Branches.expand i.getNat d.getNat
  let cmds := built.raw.getArgs
  if cmds.size != refs.size then Macro.throwError "different command counts"
  for h : j in [:cmds.size] do
    let some ref := refs[j]? | Macro.throwError "missing original"
    if !same cmds[j] ref.raw then
      Macro.throwError s!"different syntax at {j}\n{repr cmds[j]}\n{repr ref.raw}"
  return ⟨mkNullNode #[]⟩
'''


def overlay(audit: bool = False) -> dict[str, str]:
    data = {n: pack(s) for n, s in originals().items()}
    pairs = Counter((int(i), int(d)) for s in data.values() for i, d in CALL.findall(s))
    leaves = sum(count * 2**d for (_, d), count in pairs.items())
    require(len(pairs) == 35 and sum(pairs.values()) == 269 and leaves == 6702, "wrong tree counts")
    helper = (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")
    if not audit:
        return {HELPER: helper, **data}
    checks = [COMPARISON, "set_option maxHeartbeats 4000000", "set_option maxRecDepth 10000"]
    for i, d in sorted(pairs):
        checks.append(f"s9_compare {i} {d} [\n{block(i, d)}]")
    checks.extend(["end Uniform2754.ChainFootprint.Branches.Audit", ""])
    return {HELPER: helper, HELPER + "Audit": "\n".join(checks)}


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
        require({n: reconstruct(actual[n]) for n in NAMES} == originals(), "source recovery failed")
    print("Emitted", len(data), "files,", sum(len(t.encode()) for t in data.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
