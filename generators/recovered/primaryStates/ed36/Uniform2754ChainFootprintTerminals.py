"""Share SmallUpper, EndTable and low-load panel commands. Keep the kernel proofs."""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ROOT as INPUT, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintTerminals"
HEADER = f"import {HELPER}\n"
PINS = {
    "upper": "113b9abe21c1ba5202dc2ada1b0583acbe6fd7fed7e4675947257cf3bc6c4d61",
    "endtable": "ac95113dc329f04e05933a2b498af7d74c17bade81245f179a473bf380183453",
    "load": "a32c6712f6d1455c1545ce59d487163f4285a802bb1ff6c080a10dc09718da66",
}
SPECS = {
    f"Uniform2754SmallUpper{h}{e}{x}": ("upper", h, e, x)
    for h in range(4) for e in range(5 if h else 1) for x in range(8 if h else 9)
}
SPECS.update({f"Uniform2754SmallPanelEndTable{q}": ("endtable", q) for q in range(9, 29)})
SPECS.update({f"Uniform2754SmallPanelLoad{q}": ("load", q) for q in range(2, 9)})
PROFILER = "set_option profiler true\n"


def originals() -> dict[str, str]:
    data = {n: (INPUT / (n + ".lean")).read_text(encoding="utf8") for n in SPECS}
    for mode, pin in PINS.items():
        digest = sha256()
        for n in sorted(data):
            if SPECS[n][0] == mode:
                digest.update((n + "\n" + data[n]).encode("utf8"))
        require(digest.hexdigest() == pin, f"unexpected {mode} inputs")
    return data


def upper(h: int, e: int, x: int) -> list[str]:
    ns = f"{h}{e}{x}"
    width = (16, 16, 32, 64)[h]
    args = f"{h} {e} {x}"
    rows = range(9 if h == 0 else 8)
    cmds = []
    for y in rows:
        cmds.append(f"def v{ns}{y} : List ℤ := eval% Generator.hintUpper {width} {int(h > 0)} {e} {x} {y}")
        cmds.append(f"theorem p{ns}{y} : page {args} {y} = v{ns}{y} := by decide +kernel")
    vs = ",".join(f"v{ns}{y}" for y in rows)
    pages = ",".join(f"page {args} {y}" for y in rows)
    proofs = ",".join(f"p{ns}{y}" for y in rows)
    cmds += [f"def a{ns} : List ℤ := eval% stack {e} [{vs}]",
             f"theorem b{ns} : band {args} = a{ns} := by\n  change stack {e} [{pages}] = _\n"
             f"  rw [{proofs}]\n  decide +kernel"]
    return cmds


def endtable(q: int) -> list[str]:
    cmds = []
    match = [f"def get (k j : ℕ) : {{v : Matrix // v = matrix {q} k j}} :=", "  match k,j with"]
    for k in range(9):
        for j in range(10-k):
            cmds.append(f"def t{k}_{j} : Matrix := eval% matrix {q} {k} {j}")
            cmds.append(f"theorem c{k}_{j} : t{k}_{j} = matrix {q} {k} {j} := by decide +kernel")
            match.append(f"  | {k}, {j} => ⟨t{k}_{j},c{k}_{j}⟩")
    match.append("  | _, _ => ⟨_,rfl⟩")
    return cmds + ["\n".join(match), "def store : Bank := fun k j => (get k j).val",
                   f"theorem valid : Correct {q} store := fun k j => (get k j).property",
                   f"def cached := dict {q} store valid"]


def load(q: int) -> list[str]:
    out = []

    def proof(n: str, goal: str, rw: str = "", count: int = 0) -> None:
        text = f"theorem {n} : {goal} = true := by"
        if rw:
            text += f"\n  rw [{rw}]"
        if count:
            text += ("\n  apply List.all_eq_true.mpr\n  intro j hj\n  have h := List.mem_range.mp hj\n"
                     f"  change j < {count} at h\n  interval_cases j")
            text += "".join(f"\n  · exact {n}_{j}" for j in range(count))
        else:
            text += ("\n  " if rw else " ") + "decide +kernel"
        out.append(text)

    if q <= 3:
        proof(f"load{q}", f"complete {q}")
        return out
    for u in (16, 32, 64):
        for b in range(11 if u == 16 else 5):
            base = f"p{q}_{u}_{b}"
            args = f"{q} {u} {b}"
            if q == 4:
                proof(base, f"page {args}")
                continue
            if b < {5: 10, 6: 3, 7: 3, 8: 1}[q]:
                proof(base, f"page {args}", "page_eq,←Daily.pageEq")
                continue
            for k in range(q+1):
                line = f"{base}_{k}"
                target = f"sectionAt {args} {k}"
                if b != 10 and k >= q-5:
                    proof(line, target, "←Daily.lineEq")
                    continue
                for j in range(q-k+1):
                    stripe = f"{line}_{j}"
                    count = q-k-j+1 if b == 10 and k+j < q-5 else 0
                    for l in range(count):
                        proof(f"{stripe}_{l}", f"EndFast.slice {q} {k} {j} {l}")
                    rw = "←EndFast.band_eq" if b == 10 else "←Daily.stripeEq"
                    proof(stripe, f"stripe {args} {k} {j}", rw, count)
                proof(line, target, count=q-k+1)
            proof(base, f"page {args}", "page_eq", q+1)
    text = (f"theorem load{q} : complete {q} = true := by\n"
            "  simp only [complete,Bool.and_eq_true]\n  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩")
    for u, start, stop in [(16, 0, 5), (32, 0, 5), (64, 0, 5), (16, 5, 11)]:
        text += ("\n  · apply List.all_eq_true.mpr\n    intro j hj\n"
                 "    have hb := List.mem_range.mp hj\n    interval_cases j")
        text += "".join(f"\n    · exact p{q}_{u}_{b}" for b in range(start, stop))
    return out + [text]


def expansion(name: str) -> list[str]:
    mode, *args = SPECS[name]
    return {"upper": upper, "endtable": endtable, "load": load}[mode](*args)


def blocks(name: str) -> list[tuple[str, list[str]]]:
    mode, *args = SPECS[name]
    cmds = expansion(name)

    def key(cmd: str) -> str:
        if mode == "load" and (m := re.match(r"theorem p(\d+)_(\d+)_(\d+)", cmd)):
            return 's9_terminal "page" ' + " ".join(m.groups())
        return f's9_terminal "{mode}" ' + " ".join(map(str, args))

    parts = [(k, list(group)) for k, group in groupby(cmds, key)]
    size = 22 if mode == "load" and args[0] > 3 else 1
    require(len(parts) == len({k for k, _ in parts}) == size, f"wrong partition {name}")
    return parts


def reconstruct(name: str, src: str) -> str:
    require(src.startswith(HEADER), f"missing helper in {name}")
    out = src[len(HEADER):]
    for marker, commands in blocks(name):
        require(out.count(marker + "\n") == 1, f"bad wrapper in {name}")
        out = out.replace(marker + "\n", "\n".join(commands) + "\n")
    if SPECS[name][0] == "load":
        key = "set_option exponentiation.threshold 240000\n"
        require(out.count(key) == 1 and PROFILER not in out, "unexpected options")
        out = out.replace(key, key + PROFILER)
    return out


AUDIT = r'''import Uniform2754ChainFootprintTerminals
import Mathlib.Tactic.Eval
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

namespace Uniform2754.ChainFootprint.Terminals.Audit
open Lean Elab Command

set_option maxHeartbeats 4000000

elab "s9_compare_terminal " mode:str args:num+ ref:str : command => do
  let some cmds := commands mode.getString (args.toList.map (·.getNat))
    | throwError "missing generated commands"
  unless String.intercalate "\n" cmds.toList ++ "\n" == ref.getString do
    throwError "source comparison failed"
  for src in cmds do
    match Parser.runParserCategory (← getEnv) `command src with
    | .ok _ => pure ()
    | .error msg => throwError "failed to parse {src}\n{msg}"

run_cmd do
  for (kind, args) in [("upper",[0,1,0]), ("upper",[0,0,9]), ("upper",[1,0,8]),
      ("upper",[1,5,0]), ("upper",[4,0,0]), ("endtable",[8]), ("endtable",[29]),
      ("page",[3,16,0]), ("page",[9,16,0]), ("page",[6,16,11]), ("page",[8,32,5]),
      ("page",[8,64,5]), ("page",[7,48,0]), ("load",[1]), ("load",[9]),
      ("load",[]), ("load",[4,1]), ("unexpected",[2])] do
    unless (commands kind args).isNone do throwError "invalid input accepted"
'''


def overlay(audit: bool = False) -> dict[str, str]:
    data = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")}
    tests = [AUDIT]
    for n, source in originals().items():
        out = HEADER + source.replace(PROFILER, "")
        for marker, cmds in blocks(n):
            ref = "\n".join(cmds) + "\n"
            require(out.count(ref) == 1, f"unexpected commands in {n}")
            out = out.replace(ref, marker + "\n")
            if audit:
                compare = marker.replace("s9_terminal", "s9_compare_terminal")
                tests.append(f"{compare} {json.dumps(ref, ensure_ascii=False)}")
        require(reconstruct(n, out) == source, f"cannot restore {n}")
        if not audit:
            data[n] = out
    if audit:
        require(len(tests) == 262, "missing comparison")
        tests.extend(["end Uniform2754.ChainFootprint.Terminals.Audit", ""])
        data[HELPER + "Audit"] = "\n".join(tests)
    return data


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="emit text comparison and parser tests for every generated declaration")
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
        require({n: reconstruct(n, actual[n]) for n in SPECS} == originals(), "source recovery failed")
    print("Emitted", len(data), "files,", sum(len(t.encode()) for t in data.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
