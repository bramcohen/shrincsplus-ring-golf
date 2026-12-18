"""Encode consecutive PairedLow masks with bit changes. Preserve each proof."""
from __future__ import annotations

import argparse
from collections import defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re

import Uniform2754ChainFootprintEmit as emit
from Uniform2754ChainStorePackEmit import ALPHABET, RANK, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintRuns"
KEYS = "Uniform2754ChainFootprintRunKeys"
HEADER = f"import {KEYS}\n"
PREFIX = "Uniform2754PairedLowRun"
PIN = "2178289c93fe170a1eb924090789c5a56829e7b00297db28a7b8417bf6edc6e0"
BRIDGES = "6306b4f871bd9d4cf2e397c026f5737a7e8bea996ae04bd3af9e31f295378351"
LOADS = range(7, 29)
BANDS = range(10, 1, -1)
WIDTH = 6 * 9 ** 3
SPACE = "Alias29.PairLite.Tape.P1.Compact"
CUT = re.compile(r"theorem part(\d+) : test raw offers (\d+) (\d+) = true := by decide \+kernel\n")
CALL = re.compile(r"(?m)^s9_(run|part|stitch) ((?:\d+ )*\d+)\n")
OPTS = ["open FastRows", "set_option maxRecDepth 66000", "set_option maxHeartbeats 250000000",
        "set_option exponentiation.threshold 750000"]


def originals() -> dict[str, str]:
    # Start from the complete CH12 overlay, including loads 22 through 27.
    out = {Path(f).stem: text for f, text in emit.data_for(LOADS).items()}
    for q in LOADS:
        done = f"{PREFIX}{q}Done"
        src = (emit.ROOT / (done + ".lean")).read_text(encoding="utf8")
        out[done] = src
        for name in re.findall(rf"(?m)^import ({PREFIX}{q}B\d+X\d+)$", src):
            require(name not in out, f"repeated part {name}")
            out[name] = (emit.ROOT / (name + ".lean")).read_text(encoding="utf8")
    digest = sha256()
    for name in sorted(out):
        digest.update((name + "\n" + out[name]).encode("utf8"))
    require(len(out) == 874 and digest.hexdigest() == PIN, "changed PairedLow source")
    return out


def encode(masks: list[int]) -> str:
    require(len(masks) == len(LOADS), "missing masks")
    previous = 0
    digits = []
    for m in masks:
        require(0 <= m < (1 << WIDTH), "mask overflow")
        delta = previous ^ m
        previous = m
        while delta:
            gap = (delta & -delta).bit_length() - 1
            if gap < 80:
                digits.append(gap)
            elif gap < 608:
                a, b = divmod(gap-80, 88)
                digits.extend((80+a, b))
            else:
                digits.extend((86, *divmod(gap-608, 88)))
            delta >>= gap+1
        digits.append(87)
    return "".join(ALPHABET[x] for x in digits)


def decode(s: str) -> list[int]:
    require(all(c in RANK for c in s), "invalid change stream")
    masks = []
    pos = value = 0
    i = 0
    while i < len(s):
        gap = RANK[s[i]]
        i += 1
        if gap == 87:
            masks.append(value)
            pos = 0
            continue
        if gap == 86:
            require(i+1 < len(s), "truncated long skip")
            gap = 608 + RANK[s[i]]*88 + RANK[s[i+1]]
            i += 2
        elif gap >= 80:
            require(i < len(s), "truncated skip")
            gap = 80 + (gap-80)*88 + RANK[s[i]]
            i += 1
        pos += gap
        require(pos < WIDTH, "changed bit outside the mask")
        value ^= 1 << pos
        pos += 1
    require(len(masks) == len(LOADS) and pos == 0, "incomplete column")
    return masks


def profile(q: int, b: int) -> str:
    return f"Profile{17 if q <= 17 else 28}B{9 if b >= 8 else 7}"


def run(q: int, b: int, mask: int) -> list[str]:
    ns = f"{SPACE}.Run{q}B{b}"
    prev = f"Run{q}B{b+1}"
    args = f"{profile(q,b)}.data {q} {8 if q < 26 else 9} {b}"
    hints = "(fun _ _ _ => 0) 0" if b == 10 else f"{prev}.offers {prev}.enormous"
    source = f"memo (fastFinish {q})" if b == 10 else f"{prev}.result"
    stage = "stage" if q == 17 else "trimStage"
    out = [f"namespace {ns}", *OPTS,
           f"def columnHints : ColumnsBuild.Hints := eval% ColumnsBuild.build\n  {args} {mask:#x}\n  {hints}",
           "def offers : Columns := ColumnsBuild.read columnHints",
           "def enormous := columnHints.2", f"def source := {source}",
           f"def raw := {stage} {args} source", f"def result := layer {q} raw offers enormous"]
    if q != 17:
        out += ["theorem digits : coherentCheck offers = true := by decide +kernel",
                f"theorem broadOK : wideTest {q} raw enormous = true := by decide +kernel"]
    return out + [f"end {ns}"]


def part(q: int, b: int, x: int, width: int) -> list[str]:
    ns = f"{SPACE}.Run{q}B{b}"
    return [f"namespace {ns}", *OPTS,
            f"theorem part{x} : test raw offers {x} {width} = true := by decide +kernel", f"end {ns}"]


def stitch(q: int, b: int, *starts: int) -> list[str]:
    d = 8 if q < 26 else 9
    prev = f"Run{q}B{b+1}"
    sched = "beginPlan" if b == 10 else f"{prev}.schedule"
    weaker = ("(by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)" if b == 10 else f"{prev}.below")
    stage = "stageLe" if q == 17 else "trimLe"
    cert = "checked" if b in (7, 9) else f"at{b}"
    f = "(fun h => False.elim (h rfl))" if b == 10 else f"(fun _ => {prev}.bounded)"
    lines = [f"theorem below : Below (play schedule {q} {d} {11-b}) result := by",
             f"  refine layerLe (q:={q}) (D:={d}) (m:={10-b}) (V:=enormous) (B:=source)",
             f"    (E:=raw) (C:=offers) (K:={sched}) (by decide) {weaker}",
             f"    ({stage} (q:={q}) (D:={d}) (B:=source) {profile(q,b)}.{cert} "
             f"(by decide) (by decide) {f}) ?_ broadOK", "  intro i"]
    for i, j in zip(starts, starts[1:]):
        lines.append(f"  by_cases h{i} : i.val < {j}")
        lines.append(f"  · exact cut part{i} _ (by omega) (by omega)")
    lines.append(f"  exact cut part{starts[-1]} _ (by omega) (by omega)")
    ns = f"Run{q}B{b}"
    return [f"namespace {ns}", f"def schedule := slot {sched} {b} offers",
            f"theorem bounded : Bounded result {q} :=\n  layerBound _ _ _ _ (coherentOfCheck digits)",
            "\n".join(lines), f"end {ns}"]


def parsed(data: dict[str, str]):
    masks = {}
    cuts = defaultdict(dict)
    for q in LOADS:
        for b in BANDS:
            stem = f"{PREFIX}{q}B{b}"
            text = data[stem]
            literals = re.findall(r"  Profile\d+B\d+\.data \d+ \d+ \d+ (0x[0-9a-f]+)\n", text)
            require(len(literals) == 1, f"expected one mask for {stem}")
            masks[q,b] = int(literals[0], 16)
            for x in range(9):
                name = f"{stem}X{x}"
                if name in data:
                    match = CUT.search(data[name])
                    require(match and x == int(match[1]) == int(match[2]), f"unexpected test in {name}")
                    cuts[q,b][x] = int(match[3])
            indices = [i for x, width in cuts[q,b].items() for i in range(x, x+width)]
            require(indices == list(range(9)), f"incorrect coverage of {stem}")
    require(sum(map(len, cuts.values())) == 654, "missing tests")
    return masks, cuts


def blocks(masks, cuts):
    for (q,b), mask in masks.items():
        stem = f"{PREFIX}{q}B{b}"
        yield stem, f"s9_run {q} {b}", run(q, b, mask)
        for x, width in cuts[q,b].items():
            yield f"{stem}X{x}", f"s9_part {q} {b} {x} {width}", part(q, b, x, width)
        starts = " ".join(map(str, cuts[q,b]))
        yield f"{PREFIX}{q}Done", f"s9_stitch {q} {b} {starts}", stitch(q, b, *cuts[q,b])


def audit_cells(masks: dict[tuple[int, int], int]) -> None:
    """Independently recompute the active k positions from 26-byte lanes."""
    cells = occupied = 0
    for (q, b), mask in masks.items():
        path = emit.ROOT / f"{PREFIX}{q}B{b}.lean"
        src = path.read_text(encoding="utf8")
        seen = set()
        active = set()
        for x, y, z, w in re.findall(r"(?m)^  \| (\d+),(\d+),(\d+) => 0x([0-9a-fA-F]+)$", src):
            coord = int(x), int(y), int(z)
            require(coord not in seen and max(coord) < 9, "invalid column coordinates")
            seen.add(coord)
            index = 81*int(x) + 9*int(y) + int(z)
            raw = bytes.fromhex(w.zfill(936))[::-1]
            require(len(raw) == 468 and any(raw), "invalid 18-lane word")
            for k in range(6):
                triple = raw[78*k:78*k+78]
                flags = [any(triple[j:j+26]) for j in (0, 26, 52)]
                require(flags[0] == flags[1] == flags[2], "inconsistent active lanes")
                if flags[0]:
                    active.add(6*index+k)
        cells += len(seen)
        occupied += len(active)
        require(mask < 1 << WIDTH and {k for k in range(WIDTH) if mask >> k & 1} == active,
                f"mask mismatch in {path.name}")
    require((cells, occupied) == (76378, 202493), "incomplete column comparison")


def make_keys(masks: dict[tuple[int, int], int]) -> str:
    body = [f"import {HELPER}", "namespace Uniform2754.ChainFootprint.Runs", "open Lean Elab Command",
            "def stream : Nat → String"]
    for b in BANDS:
        text = encode([masks[q,b] for q in LOADS])
        body.append(f'  | {b} => "{text}"')
    body += ['  | _ => ""', '',
             'elab "s9_run " q:num b:num : command =>',
             "  execute (stage q.getNat b.getNat (stream b.getNat))",
             "end Uniform2754.ChainFootprint.Runs", ""]
    return "\n".join(body)


def reconstruct(data: dict[str, str]) -> dict[str, str]:
    streams = re.findall(r'(?m)^  \| (\d+) => "([^"]+)"$', data[KEYS])
    require([int(b) for b,_ in streams] == list(BANDS), "incomplete streams")
    masks = {(q, int(b)): m for b,s in streams for q,m in zip(LOADS, decode(s))}
    require(make_keys(masks) == data[KEYS], "noncanonical stream file")

    def expand(call):
        q, b, *more = map(int, call[2].split())
        if call[1] == "run":
            require(not more, "unexpected run parameters")
            cmds = run(q, b, masks[q,b])
        elif call[1] == "part":
            cmds = part(q, b, *more)
        else:
            cmds = stitch(q, b, *more)
        return "\n".join(cmds) + "\n"

    out = {}
    for n, source in data.items():
        if n in (HELPER, KEYS):
            continue
        is_run = bool(re.fullmatch(PREFIX + r"\d+B\d+", n))
        require(source.count(HEADER) == int(is_run) and source.startswith(HEADER) == is_run,
                f"unexpected stream dependency in {n}")
        src, count = CALL.subn(expand, source.removeprefix(HEADER))
        require(count == (9 if n.endswith("Done") else 1), f"unexpected command count in {n}")
        out[n] = src
    return out


AUDIT = r'''import Uniform2754ChainFootprintRunKeys
import Mathlib.Tactic.Eval

namespace Uniform2754.ChainFootprint.Runs.Audit
open Lean Elab Command

set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option Elab.async false

elab "s9_check_run " kind:str args:num+ ref:str : command => do
  let outcome := match kind.getString, args.toList.map (·.getNat) with
    | "run", [q,b] => stage q b (stream b)
    | "part", [q,b,x,n] => part q b x n
    | "stitch", q::b::xs => stitch q b xs
    | _, _ => none
  let some cmds := outcome | throwError "unexpected parameters"
  unless String.intercalate "\n" cmds.toList ++ "\n" == ref.getString do
    throwError "changed declarations"
  for src in cmds do
    match Parser.runParserCategory (← getEnv) `command src with
    | .ok _ => pure ()
    | .error msg => throwError "failed to parse {src}\n{msg}"

macro "s9_mask% " q:num b:num : term => do
  let some masks := unpack (stream b.getNat) | Macro.throwError "invalid bit changes"
  let some m := masks[q.getNat-7]? | Macro.throwError "invalid load"
  return ⟨(Syntax.mkNumLit (toString m)).raw⟩

run_cmd do
  for b in [2:11] do
    let s := stream b
    for bad in [s ++ "}", s ++ "#", (s.dropEnd 1).toString, s ++ "{", "-" ++ s, "{{{" ++ s] do
      unless (unpack bad).isNone do throwError "invalid stream accepted"
  for bad in [stage 6 10 "", stage 29 10 "", part 7 1 0 8, part 7 10 0 0,
      part 28 10 7 3, stitch 29 2 [0], stitch 28 2 [], stitch 7 3 [1],
      stitch 10 2 [0,3,3], stitch 17 8 [0,4,2], stitch 10 2 [0,9]] do
    unless bad.isNone do throwError "invalid command accepted"
'''


def ordered(data: dict[str, str], complete: bool = False) -> dict[str, str]:
    """For a production check, also rebuild the 46 intervening consumers."""
    files = data.copy()
    deps = {}
    pending = list(files)
    while pending:
        n = pending.pop()
        imports = re.findall(r"(?m)^import ([\w.]+)$", files[n])
        if complete:
            for d in imports:
                if d.startswith(PREFIX) and d not in files:
                    files[d] = (emit.ROOT / (d + ".lean")).read_text(encoding="utf8")
                    pending.append(d)
        deps[n] = [d for d in imports if d in files]
    if complete:
        extra = sorted(files.keys() - data.keys())
        digest = sha256()
        for n in extra:
            digest.update((n + "\n" + files[n]).encode("utf8"))
        require(len(extra) == 46 and digest.hexdigest() == BRIDGES, "unexpected run dependencies")
    return {n: files[n] for n in TopologicalSorter(deps).static_order()}


def overlay(audit: bool = False) -> dict[str, str]:
    source = originals()
    masks, cuts = parsed(source)
    if audit:
        audit_cells(masks)
    helpers = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8"),
               KEYS: make_keys(masks)}
    data = {**helpers, **source}
    tests = [AUDIT]
    for n, marker, cmds in blocks(masks, cuts):
        ref = "\n".join(cmds) + "\n"
        require(data[n].count(ref) == 1, f"unexpected declarations in {n}")
        data[n] = data[n].replace(ref, marker + "\n")
        kind, args = marker[3:].split(" ", 1)
        if kind == "run":
            data[n] = HEADER + data[n]
        if audit:
            tests.append(f's9_check_run "{kind}" {args} {json.dumps(ref, ensure_ascii=False)}')
            if kind == "run":
                q, b = map(int, args.split())
                name = f"bits{q}_{b}"
                tests.append(f"theorem {name} : (s9_mask% {args} : Nat) = {masks[q,b]:#x} := rfl")
                tests.append(f"#print axioms {name}")
    require(reconstruct(data) == source, "whole-file recovery failed")
    if audit:
        require(len(tests) == 1447, "unexpected test count")
        tests.extend(["end Uniform2754.ChainFootprint.Runs.Audit", ""])
        return {**helpers, HELPER + "Audit": "\n".join(tests)}
    return ordered(data)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="audit the original cells and emit Lean expansion and mask checks")
    parser.add_argument("--check", action="store_true", help="run Lean and include the intervening imports for a production check")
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
        require(reconstruct(actual) == originals(), "source recovery failed")
    print("Emitted", len(data), "files,", sum(len(t.encode()) for t in data.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        plan = ordered(data, complete=not args.audit)
        for name, text in plan.items():
            if name not in data:
                with (dest / (name + ".lean")).open("xb") as f:
                    f.write(text.encode("utf8"))
        verify(dest, plan)


if __name__ == "__main__":
    main()
