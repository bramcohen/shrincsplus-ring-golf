#!/usr/bin/env python3
"""Reproduce seven time-gate patch candidates for the pinned integration tree.

The patch files are independent review inputs. The generator does not apply
them, compile Lean, or change the current checkout.
"""

import argparse
from collections import Counter
from difflib import unified_diff
from functools import cache
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
REVISION = "115270e05d536404017f8448e07feb65c8134b4a"
EARLY_GRID = "Uniform2754RimArithmeticFusionEarly34DataClosed2752"
FRESH_GRID = "Uniform2754RimArithmeticEndIntervalFresh28"
ENDPOINTS = "Uniform2754RimArithmeticEndExact78Closed2752"
FUSION_SCALE = 1020 * 32400

GRID_ROW = re.compile(r"^private def (g\d+_(\d+)) : List ℤ := \[(.*)\]$", re.M)
LONG_DECIMAL = re.compile(r"(?<![\w'])\d{80,}(?![\w'])")
BATCH_TARGETS = (
    ("Uniform2752FinalPProductCell8_16StepC", r"(?:cSub_eq|cMeta_ok)_\w+"),
    ("Uniform2752FinalPProductCell9_16StepG", r"radSub_eq_\d+"),
    ("Uniform2752FinalPProductCell10_16StepG", r"radSub_eq_\d+"),
    ("Uniform2752FinalPProductCell6_16Data", r"(?:wf_ok|step_ok)_\w+"),
    ("Alias29Check07B", r"q\d+[LR]+"),
    ("Uniform2754Load15Stage1LL", r"q\d+[LR]+"),
    ("Uniform2754Load17Stage1", r"q\d+[LR]+"),
)


@cache
def source(module):
    return subprocess.check_output(
        ["git", "show", f"{REVISION}:src/{module}.lean"],
        cwd=ROOT,
        encoding="utf-8",
    )


def write_patch(destination, changes):
    diff = []
    for module, updated in changes:
        path = f"src/{module}.lean"
        diff.extend(unified_diff(
            source(module).splitlines(keepends=True),
            updated.splitlines(keepends=True),
            fromfile=f"a/{path}",
            tofile=f"b/{path}",
        ))
    destination.write_text("".join(diff), encoding="utf-8")


def grid_rows(module):
    text = source(module)
    definitions = {
        name: [int(value, 16) for value in payload.split(",")]
        for name, _, payload in GRID_ROW.findall(text)
    }
    listing = re.search(r"^def grid : Cap\.Grid := \[(.*)\]$", text, re.M)
    if listing is None:
        raise ValueError(f"{module}: missing grid listing")
    return [
        [] if name == "[]" else definitions[name]
        for name in listing[1].split(",")
    ]


def shared_fresh_grid():
    early = grid_rows(EARLY_GRID)
    fresh = grid_rows(FRESH_GRID)
    scale = FUSION_SCALE**6
    if (len(early), len(fresh)) != (350, 290):
        raise ValueError("unexpected degree-34 or degree-28 grid shape")
    for group in range(10):
        for centers in range(29):
            row = early[group * 35 + centers][:29 - centers]
            expected = fresh[group * 29 + centers]
            if [value * scale for value in expected] != row:
                raise ValueError(f"grid projection differs at {group}, {centers}")

    old = source(FRESH_GRID)
    header = old[:old.index("private def g00_0")].replace(
        "import Uniform2754RimArithmeticEndIntervalBridge",
        f"import {EARLY_GRID}",
    )
    grid = f"""def grid : Cap.Grid :=
  let scale : ℤ := {scale}
  (List.range 10).flatMap fun group =>
    (List.range 29).map fun centers =>
      let row := ClosedEarly34.grid[group * 35 + centers]?.getD []
      (row.take (29 - centers)).map fun value => value / scale
"""
    return [(FRESH_GRID, header + grid + old[old.rindex("\nend "):])]


def chain_hex():
    changes = []
    for suffix in ("x2Big", "x3Big", "x2Small", "x3Small"):
        module = f"Uniform2754ChainRadiusProofJointLate22{suffix}"
        updated, count = LONG_DECIMAL.subn(
            lambda match: hex(int(match[0])), source(module)
        )
        if not count:
            raise ValueError(f"{module}: no long decimal literals")
        changes.append((module, updated))
    return changes


def batched_checks():
    changes = []
    for module, allowed in BATCH_TARGETS:
        text = source(module)
        lines = text.splitlines(keepends=True)
        pattern = re.compile(
            r"^(?P<private>private )?theorem (?P<name>" + allowed
            + r") : (?P<prop>[^\n]+) := by decide \+kernel\s*$"
        )
        updated = []
        line_index = 0
        group_index = 0
        while line_index < len(lines):
            group = []
            for line in lines[line_index:line_index + 4]:
                match = pattern.fullmatch(line)
                if match is None:
                    break
                group.append(match)
            names = [match["name"] for match in group]
            # A combined proof cannot refer to one of its projected theorems.
            references_group = any(
                re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", match["prop"])
                for match in group
                for name in names
            )
            if len(group) < 2 or references_group:
                updated.append(lines[line_index])
                line_index += 1
                continue
            shared = f"sharedKernelCheck{group_index}"
            if shared in text:
                raise ValueError(f"{module}: name already exists: {shared}")
            propositions = " ∧\n    ".join(f"({match['prop']})" for match in group)
            updated.append(f"private theorem {shared} :\n    {propositions} := by decide +kernel\n")
            for index, match in enumerate(group):
                field = ".2" * index + (".1" if index < len(group) - 1 else "")
                visibility = match["private"] or ""
                updated.append(
                    f"{visibility}theorem {match['name']} : {match['prop']} := {shared}{field}\n"
                )
            line_index += len(group)
            group_index += 1
        if not group_index:
            raise ValueError(f"{module}: no contiguous groups of closed checks")
        changes.append((module, "".join(updated)))
    return changes


def shared_rank_literals():
    module = "Uniform2752FinalPProductEBankDefs"
    text = source(module)
    start = text.index("def sharedRawRankGroup")
    end = text.index("def sharedRankGroupLeaf", start)
    body = text[start:end]
    pattern = re.compile(r"(?<![\w'])\b0x[0-9A-Fa-f]{32,}\b")
    names = {}
    declarations = []
    for literal, count in Counter(pattern.findall(body)).items():
        name = f"sharedRankWord{len(names)}"
        declaration = f"private abbrev {name} : Nat := {literal}\n"
        if count >= 2 and (len(literal) - len(name)) * count > len(declaration):
            if name in text:
                raise ValueError(f"{module}: name already exists: {name}")
            names[literal] = name
            declarations.append(declaration)
    if not names:
        raise ValueError(f"{module}: no profitable rank literals to share")
    body = pattern.sub(lambda match: names.get(match[0], match[0]), body)
    return [(module, text[:start] + "".join(declarations) + "\n" + body + text[end:])]


def pure_builder_probe():
    builders = [
        (f"Uniform2754RimArithmeticScaleAdaptiveCompact{group}",
         r"^(def right\d+ : Endpoints := )eval% ")
        for group in (501, 502, 503, 513)
    ]
    builders.extend((
        ("Uniform2752FinalPProductFullLowDefs", r"^(def lowBank0 : CellCommon\.NatBank :=) eval%"),
        ("Uniform2752FinalPProductCell6_16Defs", r"^(def gSub_0_6_16 : NatBank := )eval% "),
    ))
    changes = []
    for module, pattern in builders:
        updated, count = re.subn(pattern, r"\1", source(module), count=1, flags=re.M)
        if not count:
            raise ValueError(f"{module}: missing first builder probe")
        changes.append((module, updated))
    return changes


def scaled_coefficients():
    text = source(EARLY_GRID)

    def restore_row(match):
        name, centers, payload = match.groups()
        centers = int(centers)
        coefficients = []
        for used, token in enumerate(payload.split(",")):
            scale = FUSION_SCALE ** (34 - centers - used)
            coefficient, remainder = divmod(int(token, 16), scale)
            if remainder:
                raise ValueError(f"{name}: value {used} does not divide exactly")
            coefficients.append(hex(coefficient))
        return f"private def {name} : List ℤ := restoreScaledRow {centers} [{','.join(coefficients)}]"

    updated, count = GRID_ROW.subn(restore_row, text)
    if count != 280:
        raise ValueError(f"{EARLY_GRID}: expected 280 scalable rows")
    helper = """private def restoreScaledRow (centers : Nat) (coefficients : List ℤ) : List ℤ :=
  coefficients.mapIdx fun used coefficient =>
    coefficient * (33048000 : ℤ) ^ (34 - centers - used)

"""
    start = updated.index("private def g00_0")
    return [(EARLY_GRID, updated[:start] + helper + updated[start:])]


def endpoint_shards():
    text = source(ENDPOINTS)
    old = "theorem candidate78Checked : crossTest 78 candidate78 = true := by decide +kernel"
    if text.count(old) != 1:
        raise ValueError(f"{ENDPOINTS}: missing exact cross-test")
    slices = [(start, min(8, 79 - start)) for start in range(0, 79, 8)]
    ranges = " ++\n        ".join(f"List.range' {start} {size}" for start, size in slices)
    names = [f"candidateRows{start}" for start, _ in slices]
    shards = "\n\n".join(
        f"private theorem {name} : (List.range' {start} {size}).all candidateRowCheck = true := by decide +kernel"
        for (start, size), name in zip(slices, names)
    )
    replacement = f"""private def candidateRowCheck (c : ℕ) : Bool :=
  crossRow (79-c) ((1020 * 32400^2)^79) (lookup candidate78 c)
    (lookup endpointNums c) (lookup endpointDens c)

{shards}

theorem candidate78Checked : crossTest 78 candidate78 = true := by
  change (List.range 79).all candidateRowCheck = true
  rw [show List.range 79 =
        {ranges} from by decide +kernel]
  simp only [List.all_append, {', '.join(names)}, Bool.and_true]"""
    return [(ENDPOINTS, text.replace(old, replacement))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True)
    args = parser.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    # Existing Lean decimal literals can be longer than Python's default limit.
    sys.set_int_max_str_digits(0)
    recipes = (
        ("01-fresh28-shared-grid.patch", shared_fresh_grid),
        ("02-chain-late-decimal-to-hex.patch", chain_hex),
        ("03-batch-closed-checks.patch", batched_checks),
        ("04-share-repeated-typed-literals.patch", shared_rank_literals),
        ("05-pure-builder-ab-probe.patch", pure_builder_probe),
        ("06-fusion-scaled-coefficients.patch", scaled_coefficients),
        ("07-endpoint-row-check-shards.patch", endpoint_shards),
    )
    for filename, generate in recipes:
        write_patch(args.out_dir / filename, generate())


if __name__ == "__main__":
    main()
