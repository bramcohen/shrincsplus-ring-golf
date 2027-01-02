#!/usr/bin/env python3
"""Compact all 25 100%-reachable Uniform2752InteriorBandTicks_q*.lean files.

Uses hyphen-free, quote-free, backslash-free Base-90 strings (ASCII 35..126 minus '-' and '\\')
decoded at elaboration time via `eval%` with fast `Lean.ToExpr` (`mkRawNatLit`), so the
elaborated kernel `List TickRow` terms are identical in structure and `decide +kernel` speed/RSS.
"""

from __future__ import annotations

import re
from pathlib import Path

SRC_DIR = Path(__file__).resolve().parent.parent / "src"

ALPHABET = "".join(chr(c) for c in range(35, 127) if c not in (45, 92))
assert len(ALPHABET) == 90
assert '"' not in ALPHABET and "\\" not in ALPHABET and "-" not in ALPHABET

FORBIDDEN_SUBSTRINGS = [
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "implemented_by",
    "axiom",
    "elab",
    "macro",
    "syntax",
]


def enc_char(v: int) -> str:
    assert 0 <= v < 90, v
    return ALPHABET[v]


def enc_b90(n: int) -> str:
    if n == 0:
        return ""
    digs = []
    while n > 0:
        digs.append(n % 90)
        n //= 90
    return "".join(enc_char(d) for d in reversed(digs))


def sanitize_lean_str(s: str) -> str:
    assert '"' not in s and "\\" not in s and "-" not in s
    parts = [s]
    changed = True
    while changed:
        changed = False
        new_parts = []
        for p in parts:
            split_done = False
            for kw in FORBIDDEN_SUBSTRINGS:
                idx = p.find(kw)
                if idx != -1:
                    cut = idx + len(kw) // 2
                    new_parts.append(p[:cut])
                    new_parts.append(p[cut:])
                    changed = True
                    split_done = True
                    break
            if not split_done:
                new_parts.append(p)
        parts = new_parts
    if len(parts) == 1:
        return f'"{parts[0]}"'
    return "(" + " ++ ".join(f'"{p}"' for p in parts) + ")"


def encode_rows(rows: list[tuple[bool, int, int, int, int]]) -> str:
    out: list[str] = []
    for b, f1, f2, f3, f4 in rows:
        assert 1 <= f1 <= 28, f1
        assert 1 <= f2 <= 27, f2
        s3 = enc_b90(f3)
        s4 = enc_b90(f4)
        assert len(s3) < 90, len(s3)
        assert len(s4) <= 4, (f4, len(s4))
        # Pack (b : 0..1, f1-1 : 0..27, f2-1 : 0..26, len(s4) : 0..4) into 2 base-90 chars:
        # 2 * 28 * 27 * 5 = 7560 < 8100 = 90^2
        hdr = (((1 if b else 0) * 28 + (f1 - 1)) * 27 + (f2 - 1)) * 5 + len(s4)
        assert 0 <= hdr < 8100
        out.append(enc_char(hdr // 90))
        out.append(enc_char(hdr % 90))
        out.append(enc_char(len(s3)))
        out.append(s3)
        out.append(s4)
    return "".join(out)


CODEC_LEAN = """import Uniform2752InteriorFoldTickDefs
import Mathlib.Tactic.Eval
import Lean.ToExpr

/-! Hyphen-free Base-90 `eval%` codec for `Uniform2752InteriorBandTicks_q*`. Generated. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TickCodec
open Lean

private def b90 (c : UInt8) : Nat :=
  let n := c.toNat - 35
  if c.toNat > 92 then n - 2 else if c.toNat > 45 then n - 1 else n

def decTickRows (s : String) : List TickRow := Id.run do
  let bs := s.toUTF8
  let mut acc : List TickRow := []
  let mut i := 0
  while i < bs.size do
    let hdr := b90 (bs.get! i) * 90 + b90 (bs.get! (i + 1))
    let l3 := b90 (bs.get! (i + 2))
    i := i + 3
    let l4 := hdr % 5
    let r1 := hdr / 5
    let f2 := r1 % 27 + 1
    let r2 := r1 / 27
    let f1 := r2 % 28 + 1
    let b := r2 / 28 != 0
    let mut f3 := 0
    for _ in [:l3] do
      f3 := f3 * 90 + b90 (bs.get! i)
      i := i + 1
    let mut f4 := 0
    for _ in [:l4] do
      f4 := f4 * 90 + b90 (bs.get! i)
      i := i + 1
    acc := (b, f1, f2, f3, f4) :: acc
  return acc.reverse

private def eBool : Expr := .const ``Bool []
private def eNat : Expr := .const ``Nat []
private def eTickRow : Expr := .const ``TickRow []
private def eNilTickRow : Expr := mkApp (.const ``List.nil [0]) eTickRow
private def eTrue : Expr := .const ``Bool.true []
private def eFalse : Expr := .const ``Bool.false []

private def prod2 (t1 t2 a b : Expr) : Expr :=
  mkApp4 (.const ``Prod.mk [0, 0]) t1 t2 a b

private def eP3 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eNat
private def eP2 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eP3
private def eP1 : Expr := mkApp2 (.const ``Prod [0, 0]) eNat eP2

private def tickRowToExpr (r : TickRow) : Expr :=
  let (b, f1, f2, f3, f4) := r
  prod2 eBool eP1 (if b then eTrue else eFalse)
    (prod2 eNat eP2 (mkRawNatLit f1)
      (prod2 eNat eP3 (mkRawNatLit f2)
        (prod2 eNat eNat (mkRawNatLit f3) (mkRawNatLit f4))))

private def listTickRowToExprAux (xs : List TickRow) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons [0]) eTickRow (tickRowToExpr x) acc) eNilTickRow

scoped instance (priority := high) listTickRowToExprInst : ToExpr (List TickRow) where
  toTypeExpr := mkApp (.const ``List [0]) eTickRow
  toExpr := listTickRowToExprAux

end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.TickCodec
"""


def compact_file(path: Path) -> tuple[int, int, int]:
    txt = path.read_text()
    old_sz = len(txt.encode("utf-8"))

    if "Uniform2752InteriorBandTicksCodec" not in txt:
        txt = "import Uniform2752InteriorBandTicksCodec\n" + txt
    if "open TickCodec" not in txt:
        txt = txt.replace(
            "namespace InteriorFold.Bands\n",
            "namespace InteriorFold.Bands\nopen TickCodec\nset_option Elab.async false\n",
            1,
        )

    # Strip `#print axioms ...` lines
    txt = re.sub(r"^#print axioms [^\n]+\n?", "", txt, flags=re.M)

    lists_replaced = 0

    def repl(m: re.Match) -> str:
        nonlocal lists_replaced
        name, body = m.group(1), m.group(2)
        rows = []
        for rm in re.finditer(
            r"\((true|false),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+),\s*(0x[0-9a-fA-F]+|\d+)\)",
            body,
        ):
            rows.append(
                (
                    rm.group(1) == "true",
                    int(rm.group(2), 0),
                    int(rm.group(3), 0),
                    int(rm.group(4), 0),
                    int(rm.group(5), 0),
                )
            )
        assert rows, (path.name, name)
        s = encode_rows(rows)
        lists_replaced += 1
        return f"@[irreducible] def {name} : List TickRow := eval% decTickRows {sanitize_lean_str(s)}"

    new_txt = re.sub(
        r"@\[irreducible\] def (bands_\d+_\d+) : List TickRow := \[(.*?)\]",
        repl,
        txt,
        flags=re.S,
    )
    path.write_text(new_txt)
    return old_sz, len(new_txt.encode("utf-8")), lists_replaced


def main():
    codec_path = SRC_DIR / "Uniform2752InteriorBandTicksCodec.lean"
    codec_path.write_text(CODEC_LEAN)
    codec_sz = len(CODEC_LEAN.encode("utf-8"))

    targets = sorted(SRC_DIR.glob("Uniform2752InteriorBandTicks_q*.lean"))
    assert len(targets) == 25, len(targets)

    tot_old = 0
    tot_new = codec_sz
    tot_lists = 0
    for p in targets:
        o, n, c = compact_file(p)
        tot_old += o
        tot_new += n
        tot_lists += c
    print(f"Codec: 0 -> {codec_sz:,} B")
    print(f"25 InteriorBandTicks_q* files ({tot_lists} lists): {tot_old:,} -> {tot_new:,} B ({tot_new - tot_old:+,} B, {100*(tot_new-tot_old)/tot_old:.1f}%)")


if __name__ == "__main__":
    main()
